"""Re-check the seven two_ends overlaps in placement.py and test a delayed fold.

The original probes return zero. In a separate instrumented run, each leaf
prints its payload and each eat prints its token. These traces test the delayed
program only. The rejected originals have no executable result to compare.
"""
import argparse
import csv
from itertools import product
from pathlib import Path
import re
import runpy
import subprocess
import tempfile


placement = runpy.run_path(str(Path(__file__).resolve().parents[1] / "placement.py"))
ARITIES = placement["SHAPES"]["two_ends"]
CASES = [(left, right, "-") for left, right in product(("a", "b", "ab"), repeat=2)
         if set(left) & set(right)]
TOKENS = {"a": "1", "b": "2"}
INPUTS = list(product(range(3), range(2)))  # (step count, endpoint)


def expected(moves):
    log = []
    for depth, end in INPUTS:
        log.append(str(10 * (end + 1) + depth))
        log.extend(TOKENS[t] for t in moves[end])
    return log


def delayed(moves, macro, trace):
    """Return a once function at each leaf and forward the IH through each step."""
    header = placement["program"](ARITIES, moves, False).split("(def probe ")[0]
    if trace:
        header = header.replace("(case (token v) v)", "(case (token v) (print_nat v))")

    def leaf(end):
        body = "zero"
        for token in reversed(moves[end]):
            arg = "x" if token == "a" else "y"
            body = f"(let r{token} Nat (eat {arg}) {body})"
        if trace:
            body = f"(let marker Nat (print_nat n) {body})"
        return f"(case (c{end} n) (lam #[once] x Tok (lam #[once] y Tok {body})))"

    # Neither a nor b is in a case body. Only the returned function gets them.
    fold = f"""(match {',s' if macro else 's'} (pi #[once] x Tok (pi #[once] y Tok Nat))
      {leaf(0)}
      {leaf(1)}
      (case (c2 n t0 h0) h0))"""
    if macro:
        header += f"(defmacro fold (s) `{fold})\n"
        fold = "(fold s)"
    program = header + f"""(def probe (pi a Tok (pi #[once] b Tok (pi #[once] s Shape Nat)))
  (lam a Tok (lam #[once] b Tok (lam #[once] s Shape
    ({fold} a b)))))
"""
    if trace:
        body = "zero"
        for depth, end in reversed(INPUTS):
            shape = f"(c{end} {10 * (end + 1) + depth})"
            for _ in range(depth):
                shape = f"(c2 zero {shape})"
            body = f"(add (probe (token 1) (token 2) {shape})\n    {body})"
        program += f"(def main Nat {body})\n"
    return program


def check_case(cli, moves, macro):
    original = placement["program"](ARITIES, moves, macro)
    with tempfile.TemporaryDirectory() as work:
        def invoke(name, source, *args):
            path = Path(work) / name
            path.write_text(source, encoding="utf-8")
            proc = subprocess.run([cli, *args, name], cwd=work, text=True, timeout=120,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            return proc.returncode, re.sub(r"\x1b\[[0-9;]*m", "", proc.stdout)

        status, output = invoke("before.lrl", original, "check")
        errors = [line for line in output.splitlines() if line.startswith("Error:")]
        if status != 1 or len(errors) != 1 or not re.match(
                r"Error: \[K0021\].*'probe'.*\[UseAfterMove\]: variable '[ab]'", errors[0]):
            raise RuntimeError(f"Unexpected baseline for {moves}: {output}")

        program = delayed(moves, macro, trace=False)
        status, output = invoke("after.lrl", program, "check")
        if status or "Error:" in output:
            raise RuntimeError(f"Delayed fold rejected:\n{program}\n{output}")

        traced = delayed(moves, macro, trace=True)
        status, output = invoke("trace.lrl", traced, "run", "--backend", "dynamic")
        if status or output.splitlines() != expected(moves) + ["Result: Nat(0)"]:
            raise RuntimeError(f"Unexpected trace:\n{traced}\n{output}")
        return (",".join(moves), "macro" if macro else "direct", "K0021/UseAfterMove",
                "accept", " ".join(output.splitlines()[:-1]), output.splitlines()[-1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cli", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    cli = args.cli.resolve(strict=True)
    assert len(CASES) == 7 and all(placement["witness"](ARITIES, m) == "-" for m in CASES)
    assert expected(("a", "a", "-")) == "10 1 20 1 11 1 21 1 12 1 22 1".split()
    rows = [check_case(cli, moves, macro) for moves in CASES for macro in (False, True)]
    with args.out.open("w", newline="", encoding="utf-8") as file:
        table = csv.writer(file, delimiter="\t", lineterminator="\n")
        table.writerow(("moves", "source", "original", "delayed", "observed_trace", "result"))
        table.writerows(rows)
    print(f"{len(rows)} rejected originals, {len(rows)} accepted delayed folds, "
          f"{len(rows) * len(INPUTS)} checked calls")


if __name__ == "__main__":
    main()
