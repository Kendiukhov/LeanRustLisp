#!/bin/sh
# Run from a fresh extraction. A failed test or a changed TSV stops the replay.
set -eu
cd "$(dirname "$0")/../../.."
exp=paper/spin_2027/experiments
tool=case_studies/tools/stage_matrix
out=$(mktemp -d "$PWD/spin-results.XXXXXXXX")
echo "Writing fresh observations to $out"
export INSTA_UPDATE=no PYTHONDONTWRITEBYTECODE=1
if [ -z "${CARGO_TARGET_DIR:-}" ]; then
    export CARGO_TARGET_DIR="$PWD/target"
fi
mkdir -p "$CARGO_TARGET_DIR"
bin="$(cd "$CARGO_TARGET_DIR" && pwd)/release"
rustc --version
python3 --version
cargo build --locked --release -p cli -p kernel
cargo build --locked --release --manifest-path "$tool/Cargo.toml"
for test in placement branches indexed repair/repair; do
    filename=$(basename "$test").tsv
    expected=$test.tsv
    if [ "$test" = repair/repair ]; then expected=repair/results.tsv; fi
    python3 "$exp/$test.py" --cli "$bin/cli" --out "$out/$filename"
    cmp "$exp/$expected" "$out/$filename"
done
python3 "$tool/run_matrix.py" --bin "$bin/stage_matrix" --root "$PWD" \
  --out "$out" --backend dynamic --jobs 3 --timeout 240 corpus=case_studies/corpus
python3 "$tool/check_against_cli.py" --cli "$bin/cli" --results "$out" \
  --out "$out/cli_check.json" --jobs 3
python3 - "$out/cli_check.json" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    summary = json.load(f)
if summary["diffs"] or summary["files"] != 100 or summary["same"] != 100:
    sys.exit("Whole-file replay mismatch")
PY
python3 "$exp/stages.py" "$out/dynamic/corpus.jsonl"
cargo test --locked --release -p cli --test case_studies --test paper_examples \
  --test case_study_corpus --no-fail-fast -- --test-threads=2
(cd mechanization && lake build LRL)
python3 "$exp/compare_lean.py" "$out"
echo "All reproduction checks passed."
