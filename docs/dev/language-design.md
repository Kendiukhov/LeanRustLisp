# Open language design questions

The items below are proposals. Existing programs keep affine use, the current recursors, and the existing signatures of native operations. Each proposal needs a compatibility decision and a test that distinguishes it from the current behavior.

## What should the channel type guarantee?

The [protocol example](../../case_studies/lrl/protocol.lrl) consumes a channel at each send. A client using the API cannot reuse the old value. The [reindexing example](../../case_studies/lrl/limits/protocol_reindex.lrl) shows that the public representation still lets a client create a new state.

1. **Restrict access to representation.** Decide whether a module can export an inductive type while hiding its constructors and recursor. Enforce access on resolved declarations, including qualified names, aliases, and macro expansions. The defining module should still construct and inspect its own values. An external reindexing client should fail.
2. **Specify completion separately.** An affine value may be dropped. A proposed opt-in obligation would require close or cancel on every return path, including errors. Test a branch that skips closing, a complete client, and a client that deliberately cancels. Ordinary affine programs should keep working.
3. **Separate inspection from induction.** Today an induction hypothesis can consume a non-copy tail before a case body uses it. A one-layer eliminator could return that tail directly. Test a generic vector tail, a rejected double use, and the existing [inductive proofs](../../case_studies/lrl/vectors.lrl).

## Which operations can appear in proofs?

Opacity stops conversion from replacing a runtime call with its placeholder body. It cannot describe the value of a file at two different times. Model effectful operations as computations with explicit sequencing and a result type for failure. Decide how to migrate current programs that use the returned value of a print or write. Validate a write followed by a read, two reads separated by a write, and a missing path.

Keep arithmetic opaque until there is an agreed binary16 specification. Test both emitters against an independent reference including rounding, infinities, signed zero, and NaNs before enabling any reduction. Keep primitive identities, types, conversion rules, and runtime implementations synchronized.

## What evidence justifies recursion?

Recursive definitions marked `WellFounded` are rejected. A future implementation could elaborate them to structural recursion over checked accessibility evidence. It must validate the relation and proof, and tie each call to a smaller witness. Include the forged `Acc` family, escaping self-reference, partial applications, and a genuine decreasing example in the acceptance tests.

## What does a reference point to?

The current native representation stores a snapshot. Specify storage identity, aliasing, writes, lifetimes, and when a guard is released before adding real mutation or locking. A first test should show a write through a unique loan followed by a read of the updated owner. Conflicting loans must still fail. Unsupported checks currently stop execution.

## Follow-up compiler work

- Compare diagnostics from `check` and `compile` on the same negative corpus. Explore retaining validated MIR bodies, including derived closures, to avoid repeating lowering. Keep post-optimization ownership checks.
- Measure proof arguments left as unit values on saturated calls. Preserve partial application, evaluation order, and capture behavior before optimizing call signatures.
- Try a parameter-list shorthand and inference for simple match motives. Compare elaborated core terms against explicit forms. For index mismatches, report both expected and actual lengths and the relevant source locations.

The Lean model covers a smaller calculus. Tests of the Rust compiler and native output are separate evidence. A paper should identify the exact fragment each theorem addresses.
