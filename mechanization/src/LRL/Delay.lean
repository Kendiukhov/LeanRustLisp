/-!
# Delaying token arguments in a unary fold

The observation is the selected leaf's payload followed by the identities
of the tokens requested by its body. The step has no demands. The model
covers one application of the rewritten fold. Compiler equivalence lies
outside its scope.
-/

namespace LRL.Delay

inductive Chain (Label : Type) : Nat → Type where
  | leaf (label : Label) (payload : Nat) : Chain Label 0
  | step {n : Nat} (payload : Nat) (tail : Chain Label n) : Chain Label (n + 1)

variable {Label Param Token : Type} {n : Nat}

/-- Identify the unique endpoint independently of the fold's handlers. -/
def endpoint : {n : Nat} → Chain Label n → Label × Nat
  | _, .leaf l p => (l, p)
  | _, .step _ tail => endpoint tail

/-- Handlers know parameter names. Only the returned function receives the
    actual tokens, supplied together as an assignment to those names. -/
def delayed (demand : Label → List Param) :
    {n : Nat} → Chain Label n → (Param → Token) → Nat × List Token
  | _, .leaf l p => fun args => (p, (demand l).map args)
  | _, .step _ tail => delayed demand tail

theorem delayed_trace (demand : Label → List Param) (t : Chain Label n)
    (args : Param → Token) :
    delayed demand t args = ((endpoint t).2, (demand (endpoint t).1).map args) := by
  induction t with
  | leaf => rfl
  | step _ _ ih => exact ih

-- Direct proofs keep even the library's extensionality axioms out of the result.
private theorem requested {args : Param → Token} {xs : List Param} {v : Token}
    (h : v ∈ xs.map args) : ∃ p, p ∈ xs ∧ args p = v := by
  induction xs with
  | nil => cases h
  | cons p ps ih =>
    cases h with
    | head => exact ⟨p, .head _, rfl⟩
    | tail _ h =>
      obtain ⟨q, hq, eq⟩ := ih h
      exact ⟨q, .tail p hq, eq⟩

/-- Every observed consumption comes from an explicit argument requested
    by the selected endpoint. This says nothing about a compiled closure layout. -/
theorem delayed_provenance (demand : Label → List Param) (t : Chain Label n)
    (args : Param → Token) {v : Token} (h : v ∈ (delayed demand t args).2) :
    ∃ p, p ∈ demand (endpoint t).1 ∧ args p = v := by
  rw [delayed_trace] at h
  exact requested h

/-- Different endpoints may request the same parameter. Only the requests
    within each individual endpoint must be distinct. -/
theorem delayed_nodup (demand : Label → List Param) (t : Chain Label n)
    (args : Param → Token) (distinct : Function.Injective args)
    (once : ∀ l, (demand l).Nodup) : (delayed demand t args).2.Nodup := by
  rw [delayed_trace]
  suffices ∀ xs : List Param, xs.Nodup → (xs.map args).Nodup from
    this _ (once (endpoint t).1)
  intro xs h
  induction h with
  | nil => exact .nil
  | cons fresh _ ih =>
    refine List.Pairwise.cons ?_ ih
    intro v hv eq
    obtain ⟨q, hq, rfl⟩ := requested hv
    exact fresh q hq (distinct eq)

/-- Curried two-token instance. Parameter false denotes x, true denotes y. -/
def delayed₂ (demand : Label → List Bool) (t : Chain Label n) (x y : Token) :=
  delayed demand t (fun p => if p then y else x)

theorem delayed₂_nodup (demand : Label → List Bool) (t : Chain Label n)
    (x y : Token) (distinct : x ≠ y) (once : ∀ l, (demand l).Nodup) :
    (delayed₂ demand t x y).2.Nodup := by
  apply delayed_nodup _ _ _ _ once
  intro a b eq
  cases a <;> cases b
  · rfl
  · exact False.elim (distinct eq)
  · exact False.elim (distinct eq.symm)
  · rfl

-- Both endpoints may request the first argument. Only the second requests both.
private def requests (label : Bool) : List Bool :=
  if label then [false, true] else [false]

example : delayed₂ requests (.leaf false 10) 1 2 = (10, [1]) := rfl

example : delayed₂ requests (.step 0 (.step 0 (.leaf true 22))) 1 2 =
    (22, [1, 2]) := rfl

-- Aliasing the two parameters would invalidate the no-duplicate claim.
example : delayed₂ requests (.leaf true 20) 1 1 = (20, [1, 1]) := rfl

end LRL.Delay
