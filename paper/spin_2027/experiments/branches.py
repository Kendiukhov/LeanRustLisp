#!/usr/bin/env python3
"""Exhaust one affine token, three operations and one free Boolean branch.

Each shape has two possible traces. Check the source form and its macro twin
separately against the same executable two-state model.
"""

import argparse
import csv
import itertools
import re
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path


ROOT = Path(__file__).resolve().parents[3]
SHAPES = list(itertools.product(("skip", "read", "consume"), repeat=4))


def self_check():
    assert bad_paths(("skip", "skip", "skip", "skip")) == "-"
    assert bad_paths(("read", "consume", "consume", "skip")) == "-"
    assert bad_paths(("read", "read", "skip", "consume")) == "-"
    assert bad_paths(("skip", "consume", "read", "read")) == "true"
    assert bad_paths(("consume", "skip", "read", "skip")) == "false"
    assert bad_paths(("consume", "read", "consume", "skip")) == "true,false"
    assert len(SHAPES) == 81 and sum(bad_paths(s) == "-" for s in SHAPES) == 35

    moved = "Error: [K0021] Ownership violation [UseAfterMove]: variable 't' is used after it was moved"
    assert classify(0, "") == ("accept", "-", "-")
    assert classify(1, moved) == ("use_after_move", "kernel", "K0021")
    assert classify(1, "Error: [F0214] mismatch\n" + moved) == ("other", "elaborator", "F0214")
    assert classify(1, "Error: [K0021] other variant")[0] == "other"
    assert classify(101, moved)[0] == "other"


def trace_safe(trace):
    live = True
    for action in trace:
        if action == "skip":
            continue
        if not live:
            return False
        if action == "consume":
            live = False
    return True  # Affine tokens may be dropped.


def bad_paths(shape):
    before, yes, no, after = shape
    return ",".join(label for label, arm in (("true", yes), ("false", no))
                    if not trace_safe((before, arm, after))) or "-"


def source(shape, variant):
    # Each read's shared borrow ends at the call. The branch flag is a parameter.
    program = """(inductive (affine) Tok (sort 1) (ctor mk_tok (pi id Nat Tok)))
(def look (pi r (Ref #[r] Shared Tok) Nat) (lam r (Ref #[r] Shared Tok) 1))
(def eat (pi t Tok Nat) (lam t Tok 2))
"""
    token, flag = (",tok", ",flag") if variant == "macro" else ("t", "b")
    expressions = {"skip": "zero", "read": f"(look (& {token}))", "consume": f"(eat {token})"}
    before, yes, no, after = (expressions[op] for op in shape)
    body = f"""(let n Nat {before}
      (let m Nat (match {flag} Nat (case (true) {yes}) (case (false) {no}))
        (add n (add m {after}))))"""
    if variant == "macro":
        program += f"(defmacro probe-body (tok flag) `{body})\n"
        body = "(probe-body t b)"
    return program + f"""(def probe (pi t Tok (pi #[once] b Bool Nat))
  (lam t Tok (lam #[once] b Bool {body})))
"""


def classify(status, output):
    clean = re.sub(r"\x1b\[[\d;]*m", "", output)
    errors = [line for line in clean.splitlines() if line.startswith("Error:")]
    if status == 0 and not errors:
        return "accept", "-", "-"
    first = errors[0] if errors else ""
    match = re.match(r"Error: \[([A-Z]+\d+)\]", first)
    code = match.group(1) if match else "?"
    stages = {"F00": "parser", "F0104": "macro_boundary", "F01": "macro",
              "F02": "elaborator", "K": "kernel", "M": "MIR", "C": "driver"}
    stage = next((name for prefix, name in stages.items() if code.startswith(prefix)), "unknown")
    if (status == 1 and len(errors) == 1 and code == "K0021"
            and "[UseAfterMove]: variable 't' is used after it was moved" in first):
        return "use_after_move", stage, code
    return "other", stage, code


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cli", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=3)
    args = parser.parse_args()
    cli = args.cli.resolve(strict=True)

    def check(case):
        shape, variant = case
        paths = bad_paths(shape)
        expected = "accept" if paths == "-" else "use_after_move"
        path = Path(directory) / ("_".join((*shape, variant)) + ".lrl")
        path.write_text(source(shape, variant), encoding="utf-8")
        run = subprocess.run([cli, "check", path], cwd=ROOT, timeout=60, text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        observed, stage, code = classify(run.returncode, run.stdout)
        if observed != expected:
            print(f"{path.name}: expected {expected}, got {observed}\n{run.stdout}", file=sys.stderr)
        return (*shape, variant, paths, expected, observed, stage, code, run.returncode)

    cases = itertools.product(SHAPES, ("direct", "macro"))
    with tempfile.TemporaryDirectory() as directory, ThreadPoolExecutor(args.jobs) as pool:
        rows = list(pool.map(check, cases))
    with args.out.open("w", newline="", encoding="utf-8") as file:
        table = csv.writer(file, delimiter="\t", lineterminator="\n")
        table.writerow(("prefix", "true", "false", "suffix", "variant", "bad_paths",
                        "expected", "observed", "stage", "code", "exit"))
        table.writerows(rows)
    mismatches = sum(row[6] != row[7] for row in rows)
    print(f"{len(SHAPES)} shapes, {len(rows)} files, {mismatches} mismatches")
    for key, count in sorted(Counter(row[7:10] for row in rows).items()):
        print(*key, count)
    return int(mismatches != 0)


if __name__ == "__main__":
    self_check()
    sys.exit(main())
