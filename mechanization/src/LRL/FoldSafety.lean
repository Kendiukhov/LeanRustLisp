import LRL.Recursor
import LRL.Affine.Schedule

/-!
Project the two observations of a fold into the existing affine semantics.
The schedules are separate runs from the all-live store. Construction
transfers ownership into handlers, it does not destroy the token.
-/

namespace LRL.Recursor
open LRL.Affine

variable {n : Nat} {arity : Fin n → Nat} {actions : Fin n → List Nat}

/-- A label's ordered outer token requests. Each token is checked separately. -/
def usesToken (actions : Fin n → List Nat) (x : Nat) (j : Fin n) : Bool :=
  (actions j).contains x

def calls (actions : Fin n → List Nat) : Tree arity → List Nat
  | .node j kids => (List.ofFn fun i => calls actions (kids i)).flatten ++ actions j

def initial (actions : Fin n → List Nat) : Tree arity → List Nat
  | .node j _ =>
    if ∀ k, arity k = 0 then actions j else (List.ofFn actions).flatten

private theorem count_body (once : ∀ j, (actions j).Nodup) (x : Nat) (j : Fin n) :
    (actions j).count x = (usesToken actions x j).toNat := by
  rw [(once j).count]
  by_cases h : x ∈ actions j <;> simp [usesToken, h]

private theorem count_children (x : Nat) (f : Fin n → List Nat) :
    (List.ofFn f).flatten.count x = (List.ofFn fun i => (f i).count x).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.count_append, ih,
        List.ofFn_succ, List.sum_cons]

theorem count_calls (once : ∀ j, (actions j).Nodup) (x : Nat) (t : Tree arity) :
    (calls actions t).count x = demand (usesToken actions x) t := by
  induction t with
  | node j kids ih =>
    rw [calls, demand, List.count_append, count_children, count_body once, Nat.add_comm]
    simp only [ih]

private theorem count_true (f : Fin n → Bool) :
    (List.ofFn f).count true = (List.ofFn fun i => (f i).toNat).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, ih, List.ofFn_succ, List.sum_cons, Nat.add_comm]
    cases f 0 <;> simp

theorem count_initial (once : ∀ j, (actions j).Nodup) (x : Nat) (t : Tree arity) :
    (initial actions t).count x = claims (usesToken actions x) t := by
  cases t with
  | node j kids =>
    rw [initial, claims]
    split
    · exact count_body once x j
    · rw [count_children, count_true]
      simp only [count_body once]

/-- Every checked token is initially available. A schedule is well owned in
    the existing calculus if its consumes can be checked in that store. -/
def Owned (xs : List Nat) : Prop :=
  ∃ S, Own [] St.empty (schedule xs) .consume S

/-- Acceptance of every token is equivalent to ownership of both projected
    schedules on every input. The leaf assumption is needed for completeness. -/
theorem schedules_iff (leaf : Fin n) (hleaf : arity leaf = 0)
    (once : ∀ j, (actions j).Nodup) :
    (∀ x, accepts arity (usesToken actions x) = true) ↔
      ∀ t : Tree arity, Owned (initial actions t) ∧ Owned (calls actions t) := by
  simp only [accepts_iff leaf hleaf, Safe, Owned, schedule_owned_iff, List.nodup_iff_count,
    count_initial once, count_calls once]
  exact ⟨fun h t => ⟨fun x => (h x t).1, fun x => (h x t).2⟩,
         fun h x t => ⟨(h t).1 x, (h t).2 x⟩⟩

/-- Safety for any finite execution prefix of the projected body calls.
    The input may be restricted by arbitrary indices. This implication
    requires no freedom to choose other inputs. -/
theorem fold_safety (once : ∀ j, (actions j).Nodup)
    (ok : ∀ x, accepts arity (usesToken actions x) = true) (t : Tree arity)
    {tr σ' t'} (hs : Steps (fun _ => true) (schedule (calls actions t)) tr σ' t') :
    tr.Nodup ∧ ¬ ConsumesDead σ' t' ∧ (Value t' ∨ ∃ o σ'' t'', Step σ' t' o σ'' t'') := by
  apply schedule_safety _ hs
  rw [List.nodup_iff_count]
  intro x
  rw [count_calls once]
  exact (sound (ok x) t).2

end LRL.Recursor
