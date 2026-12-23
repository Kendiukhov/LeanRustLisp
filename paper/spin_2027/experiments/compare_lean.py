"""Replay Rust admissions and printed calls against the executable Lean models.

Run after lake build LRL.Recursor LRL.Delay. Static checks compare acceptance
only. The delay model compares the complete payload and token list per call.
"""
import argparse
import csv
from itertools import product
from pathlib import Path
import re
import runpy
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
SOURCES = ("direct", "macro")
VERDICTS = {"accept", "UseAfterMove", "ConsumedInRepeatedScope"}


def placement_cases():
    # Reuse the generator only for the input universe and trace metadata.
    spec = runpy.run_path(str(HERE / "placement.py"))
    for shape, arity in spec["SHAPES"].items():
        for moves in product(spec["MOVES"], repeat=len(arity)):
            trace = spec["witness"](arity, moves)
            uses = [[token in case for case in moves] for token in "ab"]
            for source in SOURCES:
                yield (shape, ",".join(moves), source, trace), (arity, uses)


def indexed_cases():
    for length, end, step, source in product(range(3), range(2), range(2), SOURCES):
        key = (str(length), str(end), str(step), source, str(end + length * step))
        yield key, ((0, 1), [[bool(end), bool(step)]])


def append_guards(lines, path, header, cases, count):
    remaining = dict(cases)
    if len(remaining) != count:
        raise SystemExit(f"Unexpected case universe for {path.name}")
    accepted = 0
    with path.open(newline="", encoding="utf-8") as file:
        rows = csv.reader(file, delimiter="\t")
        if next(rows, None) != header.split():
            raise SystemExit(f"{path}: unexpected header")
        for line, row in enumerate(rows, 2):
            key = tuple(row[:-1])
            if key not in remaining or row[-1] not in VERDICTS:
                raise SystemExit(f"{path}:{line}: invalid or duplicate observation {row}")
            arity, uses = remaining.pop(key)
            check = f"accepts (n := {len(arity)}) {list(arity)}.get"
            tests = " && ".join(f"{check} {str(flags).lower()}.get" for flags in uses)
            admitted = row[-1] == "accept"
            accepted += admitted
            lines.append(f"#guard ({tests}) == {str(admitted).lower()}  -- {path.name}:{line} {' '.join(row)}")
    if remaining:
        raise SystemExit(f"{path}: missing {len(remaining)} observations, e.g. {next(iter(remaining))}")
    return accepted


def append_traces(lines, directory):
    path = directory / "repair.tsv"
    if not path.exists():
        path = directory / "repair/results.tsv"
    # Inputs to the six calls in repair.py, in execution order.
    chains = ("(.leaf false 10)", "(.leaf true 20)",
              "(.step 0 (.leaf false 11))", "(.step 0 (.leaf true 21))",
              "(.step 0 (.step 0 (.leaf false 12)))", "(.step 0 (.step 0 (.leaf true 22)))")
    remaining = {(f"{x},{y},-", source) for x, y in product(("a", "b", "ab"), repeat=2)
                 if set(x) & set(y) for source in SOURCES}
    count = 0
    with path.open(newline="", encoding="utf-8") as file:
        rows = csv.reader(file, delimiter="\t")
        if next(rows, None) != "moves source original delayed observed_trace result".split():
            raise SystemExit(f"{path}: unexpected header")
        for line, row in enumerate(rows, 2):
            key = tuple(row[:2])
            if (len(row) != 6 or key not in remaining or row[2:4] != ["K0021/UseAfterMove", "accept"]
                    or row[5] != "Result: Nat(0)" or not re.fullmatch(r"[0-9]{1,2}( [0-9]{1,2})*", row[4])):
                raise SystemExit(f"{path}:{line}: invalid or duplicate observation {row}")
            remaining.remove(key)
            # Two-digit payloads delimit calls. Lean checks the observed payloads
            # and ordered token IDs, including omissions and extra consumptions.
            calls = []
            for value in map(int, row[4].split()):
                if value >= 10:
                    calls.append((value, []))
                elif calls:
                    calls[-1][1].append(value)
                else:
                    raise SystemExit(f"{path}:{line}: missing first payload")
            if len(calls) != len(chains):
                raise SystemExit(f"{path}:{line}: expected six calls")
            left, right = (str([t == "b" for t in arm]).lower() for arm in row[0].split(",")[:2])
            demand = f"(fun side : Bool => if side then {right} else {left})"
            for chain, observed in zip(chains, calls):
                lines.append(f"#guard LRL.Delay.delayed₂ {demand} {chain} 1 2 == {observed}"
                             f"  -- {path.name}:{line} {row[0]} {row[1]}")
                count += 1
    if remaining:
        raise SystemExit(f"{path}: missing {len(remaining)} observations")
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="directory with placement, indexed and repair results")
    directory = parser.parse_args().directory
    lines = ["import LRL.Recursor", "import LRL.Delay", "open LRL.Recursor"]
    tables = [("placement.tsv", "shape moves source duplicate_trace verdict", placement_cases(), 224),
              ("indexed.tsv", "length end step source demand verdict", indexed_cases(), 24)]
    totals = []
    for name, header, cases, count in tables:
        accepted = append_guards(lines, directory / name, header, cases, count)
        totals.append((name, count, accepted))
    calls = append_traces(lines, directory)
    with tempfile.TemporaryDirectory() as work:
        replay = Path(work) / "Replay.lean"
        replay.write_text("\n".join(lines) + "\n", encoding="utf-8")
        proc = subprocess.run(["lake", "env", "lean", replay], cwd=HERE.parents[2] / "mechanization",
                              text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode:
        # Map errors in the temporary file back to the input rows.
        for line in re.findall(r"Replay\.lean:(\d+):\d+: error", proc.stdout):
            print(lines[int(line) - 1])
        raise SystemExit(proc.stdout or f"Lean exited with status {proc.returncode}")
    for name, count, accepted in totals:
        print(f"{name}: {count} verdicts agree ({accepted} admitted, {count - accepted} rejected)")
    print(f"Lean and Rust agree on {sum(group[1] for group in totals)} admission decisions and {calls} printed calls.")


if __name__ == "__main__":
    main()
