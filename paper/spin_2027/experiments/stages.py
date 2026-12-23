"""Reproduce the paired first-failure counts from one stage_matrix corpus.jsonl."""
import argparse
from collections import Counter, defaultdict
import csv
import json
from pathlib import Path


MANIFEST = Path(__file__).resolve().parents[3] / "case_studies/corpus/manifest.tsv"
# Regression targets for the paper. All observations come from the JSON records.
EXPECTED = {"kernel + M100": 13, "kernel + lowering": 1, "kernel only": 3,
            "MIR only": 6, "elaborator": 4, "inductive": 2, "macro only": 2,
            "accepted": 19}


def first_failure(name, rows):
    """Return the first CLI diagnostic and the independent MIR verdict, if run."""
    for row in rows:
        stages = (s for s in row.values() if isinstance(s, dict))
        if (row["record"] == "crash" or row.get("code") == "panic"
                or any(s.get("panic") or s.get("phase") == "panic" for s in stages)):
            raise SystemExit(f"{name}: crash or panic")
        if row.get("inconsistent") or (row["record"] == "def" and not row["consistent"]):
            raise SystemExit(f"{name}: inconsistent stage replay")
    header = rows[0]
    if header["status"] == "expansion_error" and len(rows) == 1:
        if header["cli"]["ok"] or header["code"] != header["cli"]["errors"][0]["code"]:
            raise SystemExit(f"{name}: inconsistent expansion replay")
        return "macro only", header["code"]
    if (header["status"] != "ok" or rows[-1]["record"] != "end"
            or header["forms"] != len(rows) - 2):
        raise SystemExit(f"{name}: incomplete or unexpected file records")
    for row in rows[1:-1]:
        if row["cli"]["ok"]:
            continue
        code = row["cli"]["errors"][0]["code"]
        if row["kind"] == "inductive":
            return "inductive", code
        if not row["elab"]["ok"]:
            return "elaborator", code
        mir = row["mir"]
        if not row["kernel_typing"]["ok"] or row["gate"]:
            raise SystemExit(f"{name}: unexpected typing or gate failure")
        if row["kernel_admit"]["ok"] and not mir["ok"]:
            return "MIR only", code
        if not row["kernel_admit"]["ok"]:
            if mir["ok"]:
                return "kernel only", code
            if not mir["lowered"] and mir["lower_error"]:
                return "kernel + lowering", code
            if {e["code"] for e in mir["ownership_errors"]} == {"M100"}:
                return "kernel + M100", code
        raise SystemExit(f"{name}: unexpected rejection {code}")
    return "accepted", "-"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("corpus", type=Path)
    files = defaultdict(list)
    with parser.parse_args().corpus.open(encoding="utf-8") as source:
        for row in map(json.loads, source):
            files[Path(row["file"]).name].append(row)
    counts = Counter()
    with MANIFEST.open(encoding="utf-8") as source:
        for pair in csv.DictReader((s for s in source if not s.startswith("#")), delimiter="\t"):
            plain, twin = pair["file"], pair["twin"]
            if plain not in files or twin not in files:
                raise SystemExit(f"missing member of pair {pair['class']}")
            left = first_failure(plain, files.pop(plain))
            right = first_failure(twin, files.pop(twin))
            # Only the macro-boundary probes have a passing handwritten twin.
            expected = "macro only" if pair["kind"] == "macro_only" else left[0]
            if left[1] != pair["code"] or right != (expected, pair["twin_code"]):
                raise SystemExit(f"pair {pair['class']}: unexpected outcomes {left}, {right}")
            counts[right[0]] += 1
    if files:
        raise SystemExit(f"unlisted files: {sorted(files)}")
    print(f"pairs: {sum(counts.values())}")
    print(f"kernel and MIR: {counts['kernel + M100'] + counts['kernel + lowering']}")
    for category in EXPECTED:
        print(f"{category}: {counts[category]}")
    if counts != EXPECTED:
        raise SystemExit(f"counts differ from paper: expected {EXPECTED}")
    print("All pairs verified, no crashes or inconsistent replays.")


if __name__ == "__main__":
    main()
