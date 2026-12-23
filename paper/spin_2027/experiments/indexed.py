"""Compare the same two case bodies at three fixed lengths."""
import argparse
import csv
from itertools import product
from pathlib import Path
import tempfile

from placement import check_source


def program(length, end, step, macro):
    token = ",x" if macro else "a"
    spend = f"(let ra Nat (eat {token}) zero)"
    fold = f"""(match {',v' if macro else 's'} Nat
      (case (end n) {spend if end else 'zero'})
      (case (step n t h) {spend if step else 'zero'}))"""
    template = f"(defmacro fold (x v) {chr(96)}{fold})" if macro else ""
    expr = "(fold a s)" if macro else fold
    return f"""(inductive (affine) Tok (sort 1) (ctor token (pi v Nat Tok)))
(def eat (pi t Tok Nat) (lam t Tok (match t Nat (case (token v) v))))
(inductive Steps (pi k Nat (sort 1))
  (ctor end (pi n Nat (Steps zero)))
  (ctor step (pi {{k Nat}} (pi n Nat (pi t (Steps k) (Steps (succ k)))))))
{template}
(def probe (pi a Tok (pi #[once] s (Steps {length}) Nat))
  (lam a Tok (lam #[once] s (Steps {length}) {expr})))
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cli", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    cli = args.cli.resolve(strict=True)
    rows = []
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "indexed.lrl"
        for n, end, step in product(range(3), range(2), range(2)):
            demand = end + n * step
            for macro in (False, True):
                source.write_text(program(n, end, step, macro), encoding="utf-8")
                verdict = check_source(cli, source)
                if (verdict == "accept") != (step == 0):
                    raise RuntimeError(f"Unexpected verdict {verdict} for {source.read_text()}")
                rows.append((n, end, step, "macro" if macro else "direct", demand, verdict))
            if rows[-1][-1] != rows[-2][-1]:
                raise RuntimeError(f"Source forms disagree: {rows[-2:]}")
    with args.out.open("w", newline="", encoding="utf-8") as output:
        writer = csv.writer(output, delimiter="\t", lineterminator="\n")
        writer.writerow(["length", "end", "step", "source", "demand", "verdict"])
        writer.writerows(rows)
    for n in range(3):
        group = [r for r in rows if r[0] == n and r[3] == "direct"]
        print("length", n, "no duplicate", sum(r[4] <= 1 for r in group),
              "accepted", sum(r[5] == "accept" for r in group))


if __name__ == "__main__":
    main()
