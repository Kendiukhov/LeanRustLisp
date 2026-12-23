import Std

/-!
Affine captures in a saturated recursor. Each label has a runtime payload,
so even a leaf supplies a handler. The input is freely generated. A handler
always demands the same distinct outer tokens, and there are no other uses.
We check one token at a time. Initial captures and body calls are separate
observations of the same resource, never two charges added together.
-/
namespace LRL.Recursor

variable {n : Nat}

/-- arity j counts direct recursive children. The payload is irrelevant here. -/
inductive Tree (arity : Fin n → Nat) where
  | node (label : Fin n) (kids : Fin (arity label) → Tree arity)

variable {arity : Fin n → Nat} {uses : Fin n → Bool}

/-- Number of fully applied case bodies requesting this token, including
    failed requests. The recursion visits every child even if its result is ignored. -/
def demand (uses : Fin n → Bool) : Tree arity → Nat
  | .node j kids => (uses j).toNat + (List.ofFn fun i => demand uses (kids i)).sum

/-- Height at most h, with leaves at height zero. -/
def Within : Nat → Tree arity → Prop
  | 0, .node j _ => arity j = 0
  | h + 1, .node _ kids => ∀ i, Within h (kids i)

/-- The sequential walk starts with one available token. A second capture fails. -/
def reserve : Bool → List Bool → Bool
  | _, [] => true
  | live, false :: tail => reserve live tail
  | false, true :: _ => false
  | true, true :: tail => reserve false tail

/-- Operational test of the two relevant saturated rules. A nonrecursive
    choice inlines a single arm. For a recursive fold we form all handlers
    and disallow moves in a repeated scope. -/
def accepts (arity : Fin n → Nat) (uses : Fin n → Bool) : Bool :=
  if ∀ j, arity j = 0 then true
  else reserve true (List.ofFn uses) &&
    decide (∀ j, uses j = true → (arity j = 0 ∧ ∀ k, arity k ≤ 1))

/-- Initial handlers requesting a transfer, without forwarding calls. For
    an immediate choice only the selected body has access to the token. -/
def claims (uses : Fin n → Bool) : Tree arity → Nat
  | .node j _ =>
    if ∀ k, arity k = 0 then (uses j).toNat else (List.ofFn uses).count true

def Safe (uses : Fin n → Bool) (t : Tree arity) : Prop :=
  claims uses t ≤ 1 ∧ demand uses t ≤ 1

private theorem reserve_iff (live : Bool) (xs : List Bool) :
    reserve live xs = true ↔ xs.count true ≤ live.toNat := by
  induction xs generalizing live with
  | nil => simp [reserve]
  | cons x xs ih =>
    cases x <;> cases live <;> simp [reserve, ih]

private theorem sum_const (k m : Nat) :
    (List.ofFn (fun _ : Fin k => m)).sum = k * m := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.ofFn_succ, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]

private theorem sum_small {k : Nat} (f : Fin k → Nat)
    (hk : k ≤ 1) (hf : ∀ i, f i ≤ 1) : (List.ofFn f).sum ≤ 1 := by
  match k with
  | 0 => simp
  | 1 => simpa [List.ofFn_succ] using hf 0
  | _ + 2 => omega

/-- The repeatability restriction implies the demand bound on trees of
    arbitrary height. A fork anywhere in the signature rules out every use. -/
theorem demand_safe
    (rule : ∀ j, uses j = true → (arity j = 0 ∧ ∀ k, arity k ≤ 1))
    (t : Tree arity) : demand uses t ≤ 1 := by
  by_cases used : ∃ j, uses j = true
  · obtain ⟨index, moves⟩ := used
    induction t with
    | node j kids ih =>
      rw [demand]
      cases h : uses j with
      | false => simpa using sum_small _ ((rule index moves).2 j) ih
      | true =>
        have empty := (rule j h).1
        rw [List.ofFn_eq_nil_iff.mpr empty]
        simp
  · have never (j : Fin n) : uses j ≠ true := fun hj => used ⟨j, hj⟩
    suffices demand uses t = 0 by omega
    induction t with
    | node j kids ih =>
      rw [demand]
      have h : uses j = false := by simpa using never j
      simp only [ih, h, Bool.toNat_false, sum_const, Nat.mul_zero, Nat.add_zero]

/-- Make a tree by filling all child positions with the same subtree. -/
private def fill (j : Fin n) (t : Tree arity) : Tree arity :=
  .node j (fun _ => t)

private theorem demand_fill (j : Fin n) (t : Tree arity) :
    demand uses (fill j t) = (uses j).toNat + arity j * demand uses t := by
  rw [fill, demand, sum_const]

/-- If a positive-arity case spends the token, nest it inside itself.
    If a leaf spends it, any fork can repeat that leaf. -/
private theorem rule_of_shallow (leaf : Fin n) (hleaf : arity leaf = 0)
    (bound : ∀ t : Tree arity, Within 2 t → demand uses t ≤ 1) :
    ∀ j, uses j = true → (arity j = 0 ∧ ∀ k, arity k ≤ 1) := by
  let base : Tree arity := .node leaf (fun i => False.elim (by have := i.isLt; omega))
  intro j hj
  have positive : 1 ≤ demand uses (fill j base) := by
    rw [demand_fill, hj, Bool.toNat_true]
    omega
  have upper (k : Fin n) : (uses k).toNat + arity k ≤ 1 := by
    have shallow : Within 2 (fill k (fill j base)) := by
      simp [Within, fill, base, hleaf]
    have h := bound _ shallow
    rw [demand_fill] at h
    exact Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ positive) _) h
  have h := upper j
  rw [hj, Bool.toNat_true] at h
  exact ⟨by omega, fun k => by have := upper k; omega⟩

/-- A witness to repeated demand can always be replaced by one of height ≤ 2.
    No bound is imposed on the original input. -/
theorem small_witness (leaf : Fin n) (hleaf : arity leaf = 0)
    (t : Tree arity) (bad : 1 < demand uses t) :
    ∃ s : Tree arity, Within 2 s ∧ 1 < demand uses s := by
  apply Classical.byContradiction
  intro none
  have bound (s : Tree arity) (hs : Within 2 s) : demand uses s ≤ 1 :=
    Nat.le_of_not_gt fun h => none ⟨s, hs, h⟩
  exact Nat.not_lt_of_ge (demand_safe (rule_of_shallow leaf hleaf bound) t) bad

/-- Acceptance protects both budgets on every input, including any
    subfamily obtained by restricting indices. -/
theorem sound (ok : accepts arity uses = true) (t : Tree arity) : Safe uses t := by
  unfold accepts at ok
  split at ok
  · rename_i plain
    cases t with
    | node j kids =>
      constructor
      · simpa [claims, plain] using Bool.toNat_le (uses j)
      · exact demand_safe (fun i _ => ⟨plain i, fun k => by rw [plain k]; decide⟩) _
  · rename_i recursive
    rw [Bool.and_eq_true, reserve_iff, decide_eq_true_eq] at ok
    constructor
    · cases t
      simpa [claims, recursive] using ok.1
    · exact demand_safe ok.2 t

/-- Converse using only depth-two inputs. A capture conflict can be
    witnessed on a leaf, independently of demand. -/
theorem complete (leaf : Fin n) (hleaf : arity leaf = 0)
    (safe : ∀ t : Tree arity, Within 2 t → Safe uses t) :
    accepts arity uses = true := by
  unfold accepts
  split
  · rfl
  · rename_i recursive
    rw [Bool.and_eq_true, reserve_iff, decide_eq_true_eq]
    constructor
    · let kids : Fin (arity leaf) → Tree arity := fun i => False.elim (by have := i.isLt; omega)
      have bound := (safe (.node leaf kids) (by
        rw [Within]
        intro i
        have := i.isLt
        omega)).1
      simpa [claims, recursive] using bound
    · exact rule_of_shallow leaf hleaf (fun t h => (safe t h).2)

/-- Exactness for free signatures with a leaf. Indexed restrictions need
    not preserve the reverse implication. -/
theorem accepts_iff (leaf : Fin n) (hleaf : arity leaf = 0) :
    accepts arity uses = true ↔ ∀ t : Tree arity, Safe uses t :=
  ⟨sound, fun h => complete leaf hleaf (fun t _ => h t)⟩

theorem accepts_iff_shallow (leaf : Fin n) (hleaf : arity leaf = 0) :
    accepts arity uses = true ↔ ∀ t : Tree arity, Within 2 t → Safe uses t :=
  ⟨fun h t _ => sound h t, complete leaf hleaf⟩

/-- A chain indexed by the exact number of steps. Label 0 is its
    unique end and label 1 is its unary constructor. -/
def chain : Nat → Tree (n := 2) Fin.val
  | 0 => .node 0 (fun i => Fin.elim0 i)
  | k + 1 => .node 1 (fun _ => chain k)

/-- The body budget at a fixed index can be smaller than the budget
    inferred for the entire family. -/
theorem chain_demand (uses : Fin 2 → Bool) (k : Nat) :
    demand uses (chain k) = (uses 0).toNat + k * (uses 1).toNat := by
  induction k with
  | zero =>
    change (uses 0).toNat + (List.ofFn (n := 0) _).sum = _
    simp
  | succ k ih =>
    change demand uses (fill 1 (chain k)) = _
    rw [demand_fill, ih, Nat.succ_mul]
    change _ + 1 * _ = _
    omega

/-- Only the step spends this token. Lengths 0 and 1 satisfy both
    budgets, length 2 is the first witness, and the family is rejected. -/
theorem length_gap :
    let step := fun j : Fin 2 => j.val == 1
    accepts Fin.val step = false ∧ (∀ k, Safe step (chain k) ↔ k ≤ 1) := by
  intro step
  refine ⟨by decide, fun k => ?_⟩
  have hc : claims step (chain k) = 1 := by
    cases k <;> rw [chain, claims] <;> decide
  rw [Safe, hc, chain_demand]
  simp [step]

-- Immediate alternatives may both demand the same token.
#guard accepts (n := 2) (fun _ => 0) (fun _ => true)
-- A unique chain end may spend it, but a step may repeat.
#guard accepts (n := 2) Fin.val (fun i => i.val == 0)
#guard !accepts (n := 2) Fin.val (fun i => i.val == 1)
-- A binary fork may reach the same leaf twice.
#guard !accepts (n := 2) (fun i => 2 * i.val) (fun i => i.val == 0)
-- With two distinct ends, formation fails before either body is selected.
#guard !accepts (n := 3) (fun i => i.val / 2) (fun i => i.val < 2)
-- More constructors and higher arities than the experimental signatures.
#guard accepts (n := 6) Fin.val (fun _ => false)
#guard !accepts (n := 6) Fin.val (fun i => i.val == 0)
end LRL.Recursor
