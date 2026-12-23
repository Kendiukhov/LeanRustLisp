import LRL.Affine.Semantics

/-!
A schedule projects an ordered list of resource requests into the affine
calculus. It models only the consumes, leaving the choice of events to the caller.
-/

namespace LRL.Affine

/-- Consume each specified location in order, discarding the unit results. -/
def schedule : List Nat → Term
  | [] => .unit
  | x :: xs => .letE .unit (.consume (.loc x)) (schedule xs)

theorem schedule_typed (xs : List Nat) : Typed [] (schedule xs) .unit := by
  induction xs with
  | nil => exact .unit
  | cons _ _ ih => exact .letE (.consume .loc) (typed_closed ih _)

/-- The tail is checked under one more binder with the head location moved. -/
private theorem own_schedule_cons (Γ : Ctx) (S : St) (x : Nat) (xs : List Nat) :
    (∃ T, Own Γ S (schedule (x :: xs)) .consume T) ↔
      S.l x = false ∧ ∃ T, Own (.unit :: Γ) (S.moveL x).push (schedule xs) .consume T := by
  constructor
  · rintro ⟨_, h⟩
    cases h with
    | letE hv hb =>
      cases hv with
      | consume hl =>
        cases hl with
        | loc live => exact ⟨live rfl, _, hb⟩
  · rintro ⟨live, _, hb⟩
    exact ⟨_, .letE (.consume (.loc (fun _ => live))) hb⟩

/-- Starting in an arbitrary state also requires every request to be live. -/
private theorem own_schedule (Γ : Ctx) (S : St) (xs : List Nat) :
    (∃ T, Own Γ S (schedule xs) .consume T) ↔
      xs.Nodup ∧ ∀ x ∈ xs, S.l x = false := by
  induction xs generalizing Γ S with
  | nil => exact ⟨fun _ => ⟨.nil, by simp⟩, fun _ => ⟨_, .unit⟩⟩
  | cons x xs ih =>
    rw [own_schedule_cons, ih, List.nodup_cons, List.forall_mem_cons]
    simp only [St.push_l, St.moveL_l]
    constructor
    · rintro ⟨live, nd, rest⟩
      refine ⟨⟨fun h => ?_, nd⟩, live, fun y hy => ?_⟩
      · simpa using rest x h
      · have available := rest y hy
        split at available
        · contradiction
        · exact available
    · rintro ⟨⟨fresh, nd⟩, live, rest⟩
      refine ⟨live, nd, fun y hy => ?_⟩
      have different : y ≠ x := fun e => fresh (e ▸ hy)
      simpa [different] using rest y hy

theorem schedule_owned_iff (xs : List Nat) :
    (∃ S, Own [] St.empty (schedule xs) .consume S) ↔ xs.Nodup := by
  simp [own_schedule, St.empty]

/-- Every finite execution prefix of a duplicate-free schedule is safe. -/
theorem schedule_safety {xs : List Nat} (h : xs.Nodup) {tr σ' t'}
    (hs : Steps (fun _ => true) (schedule xs) tr σ' t') :
    tr.Nodup ∧ ¬ ConsumesDead σ' t' ∧ (Value t' ∨ ∃ o σ'' t'', Step σ' t' o σ'' t'') := by
  obtain ⟨_, ho⟩ := (schedule_owned_iff xs).mpr h
  exact affine_safety (schedule_typed xs) ho hs

end LRL.Affine
