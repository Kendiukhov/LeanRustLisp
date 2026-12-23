"""Recompute the admission comparisons from the recorded case placements."""
import csv
from collections import Counter
from pathlib import Path
import sys


def main():
    source = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("placement.tsv")
    with source.open(encoding="utf-8") as observations:
        rows = list(csv.DictReader(observations, delimiter="\t"))
    counts = {name: Counter() for name in ("construction", "demand", "both")}
    reasons = Counter()
    seen = set()
    for row in rows:
        key = (row["shape"], row["moves"], row["source"])
        if key in seen:
            raise SystemExit(f"Duplicate observation: {key}")
        seen.add(key)
        captures = row["moves"].split(",")
        separate = row["shape"] == "choice" or all(
            sum(x in case for case in captures) <= 1 for x in "ab")
        single = row["duplicate_trace"] == "-"
        admitted = row["verdict"] == "accept"
        if admitted != (separate and single):
            raise SystemExit(f"Unexpected verdict: {row}")
        if row["source"] == "direct":
            if not single:
                reasons[row["verdict"]] += 1
            for name, predict in (("construction", separate), ("demand", single),
                                  ("both", separate and single)):
                counts[name]["predicted"] += int(predict)
                counts[name]["model only"] += int(predict and not admitted)
                counts[name]["compiler only"] += int(admitted and not predict)
    print("Witnessed rejections", dict(reasons))
    for name, group in counts.items():
        print(name, dict(group))


if __name__ == "__main__":
    main()
