# Checking affine captures in recursive folds

An affine token can be consumed at most once. Two case handlers can capture
the same token even when only one handler runs. A single handler can also
consume the token repeatedly as a fold visits the input tree. The experiments
check both ways that reuse can arise.

## Check the recorded results

Run these commands from the repository root with Python 3.9 or later and
Lean via elan. The [toolchain file](../../../mechanization/lean-toolchain)
selects the Lean version.

```sh
exp=paper/spin_2027/experiments
shasum -a 256 -c paper/spin_2027/COMPILER.sha256
(cd mechanization && lake build LRL)
python3 -B "$exp/compare_lean.py" "$exp"
python3 -B "$exp/stages.py" "$exp/observed/dynamic/corpus.jsonl"
python3 -B "$exp/predictions.py"
```

The [fold model](../../../mechanization/src/LRL/Recursor.lean) assumes
freely generated trees with a leaf and fixed token demands per case.
[FoldSafety](../../../mechanization/src/LRL/FoldSafety.lean) connects the
check to execution of the token requests in the affine calculus.
[Delay](../../../mechanization/src/LRL/Delay.lean) studies passing tokens
to the selected handler after folding a chain. Agreement with the Rust
compiler is tested on generated programs. The proofs cover the models.

| Recorded evidence | What to check |
| --- | --- |
| [224 placements](placement.tsv) and [24 indexed cases](indexed.tsv) | Compare Lean and Rust acceptance for direct and macro-generated programs. |
| [14 delayed folds](repair/results.tsv) | Check the selected payload and token order across 84 calls. |
| [162 branch cases](branches.tsv) | Compare the compiler with a model that tracks whether the token is still available. |
| [Stage records](observed/dynamic/corpus.jsonl) and [CLI comparison](observed/cli_check.json) | Locate the first failure in each of 50 program pairs and compare whole-file outcomes for all 100 files. |

## Regenerate the observations

From a clean checkout, run `sh paper/spin_2027/experiments/reproduce.sh`.
This also requires a POSIX shell, Cargo, Rust and a native linker. The
recorded run used Rust 1.78.0. The script writes a fresh `spin-results.*`
directory, compares the four generated TSV files byte for byte, checks the
stage harness against the CLI, runs the case-study tests and repeats the
Lean comparison with the new observations.
