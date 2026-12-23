"""Enumerate affine capture placements in four recursor shapes.

The external specification interprets each input tree as a sequence of selected
case bodies. It intentionally ignores ownership transfers at closure creation.
Compare this idealization with the actual checker, never with a second
implementation of its rules. Python 3.9+, no third-party packages.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
from itertools import product
from pathlib import Path
import re
import subprocess
import tempfile


# Arity counts direct recursive children. All constructors also take a Nat
# payload, ensuring even a leaf's minor premise is a function.
SHAPES = {"choice": (0, 0), "chain": (0, 1),
          "two_ends": (0, 0, 1), "tree": (0, 2)}
MOVES = ("-", "a", "b", "ab")


def visits(arities, height):
    """All postorder traces for finite input trees of height at most height."""
    children = visits(arities, height - 1) if height else []
    return [sum(branches, ()) + (label,)
            for label, arity in enumerate(arities)
            for branches in product(children, repeat=arity)]


def witness(arities, moves):
    for trace in visits(arities, 2):
        history = "".join(moves[node] for node in trace)
        if any(history.count(token) > 1 for token in "ab"):
            return "".join(map(str, trace))
    return "-"


def program(arities, moves, macro):
    declarations, cases = [], []
    for i, arity in enumerate(arities):
        children = "".join(f" (pi t{j} Shape" for j in range(arity))
        fields = "".join(f" t{j} h{j}" for j in range(arity))
        declarations.append(f"(ctor c{i} (pi n Nat{children} Shape{')' * arity}))")
        body = "zero"
        for token in reversed(moves[i].strip("-")):
            arg = ("," if macro else "") + token
            body = f"(let r{token} Nat (eat {arg}) {body})"
        cases.append(f"(case (c{i} n{fields}) {body})")
    form = "(match " + (",s" if macro else "s") + " Nat " + " ".join(cases) + ")"
    template = "(defmacro fold (a b s) " + chr(96) + form + ")" if macro else ""
    expr = "(fold a b s)" if macro else form
    return f"""(inductive (affine) Tok (sort 1) (ctor token (pi v Nat Tok)))
(def eat (pi t Tok Nat) (lam t Tok (match t Nat (case (token v) v))))
(inductive Shape (sort 1) {' '.join(declarations)})
{template}
(def probe (pi a Tok (pi #[once] b Tok (pi #[once] s Shape Nat)))
  (lam a Tok (lam #[once] b Tok (lam #[once] s Shape {expr}))))
"""


def check_source(cli, source):
    proc = subprocess.run([cli, "check", source.name], stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, cwd=source.parent, text=True, timeout=240)
    output = re.sub(r"\x1b\[[0-9;]*m", "", proc.stdout)
    code = "accept"
    if proc.returncode:
        reason = re.search(r"Error: \[K0021\].*?'probe'.*?Ownership violation \[(\w+)\]", output)
        if proc.returncode != 1 or not reason:
            raise RuntimeError(f"Unexpected failure in {source.name}\n{source.read_text()}\n{output}")
        code = reason[1]
    elif "Error:" in output:
        raise RuntimeError(output)
    return code


def run(cli, directory, entry):
    shape, moves, macro = entry
    arities = SHAPES[shape]
    variant = "macro" if macro else "direct"
    source = directory / (shape + "_" + "_".join(moves) + "_" + variant + ".lrl")
    source.write_text(program(arities, moves, macro), encoding="utf-8")
    code = check_source(cli, source)
    return (shape, ",".join(moves), variant, witness(arities, moves), code)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cli", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=3)
    args = parser.parse_args()
    # Oracle controls: exclusive cases, two step visits and two leaf visits.
    assert witness((0, 0), ("a", "a")) == "-"
    assert witness((0, 0, 1), ("a", "a", "-")) == "-"
    assert witness((0, 1), ("-", "a")) == "011"
    assert witness((0, 2), ("a", "-")) == "001"
    entries = [(name, moves, macro) for name, arities in SHAPES.items()
               for moves in product(MOVES, repeat=len(arities)) for macro in (False, True)]
    cli = args.cli.resolve()
    with tempfile.TemporaryDirectory() as work, ThreadPoolExecutor(args.jobs) as pool:
        rows = list(pool.map(lambda e: run(cli, Path(work), e), entries))
    with args.out.open("w", newline="", encoding="utf-8") as output:
        writer = csv.writer(output, delimiter="\t", lineterminator="\n")
        writer.writerow(["shape", "moves", "source", "duplicate_trace", "verdict"])
        writer.writerows(rows)
    for name in SHAPES:
        direct = [r for r in rows if r[0] == name and r[2] == "direct"]
        print(name, "assignments", len(direct), "duplicate witnesses",
              sum(r[3] != "-" for r in direct), "accepted", sum(r[4] == "accept" for r in direct),
              "accepted with witness", sum(r[4] == "accept" and r[3] != "-" for r in direct))
    print("Different diagnostics between twins", sum(a[4] != b[4] for a, b in zip(rows[::2], rows[1::2])))


if __name__ == "__main__":
    main()
