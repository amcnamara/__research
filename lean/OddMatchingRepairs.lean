import IndependentBlockSum

/-! Conditional on the host-edge mask, each block has its own list of
    internal perfect matching completions. The marked choices contain
    at least one internal odd component of the complementary two-factor. -/
namespace OddMatchingRepairs
open IndependentBlockSum

variable {α β : Type} (choices : β → List α) (bad : β → α → Bool)

def factor (b : β) (x : α) : Nat := if bad b x then 104 else 208

def defects : List β → List α → Nat
  | b :: bs, x :: xs => (bad b x).toNat + defects bs xs
  | _, _ => 0

theorem localSum (b : β) (xs : List α) :
    (xs.map (factor bad b)).sum + 104 * (xs.filter (bad b)).length = 208 * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : bad b x <;>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, h, Bool.false_eq_true,
        if_false, if_true, List.length_cons] <;>
      simp [factor, h] at * <;> omega

theorem massBound (blocks : List β)
    (h : ∀ b ∈ blocks, 21 * (choices b).length ≤ 104 * ((choices b).filter (bad b)).length) :
    product (blocks.map fun b => ((choices b).map (factor bad b)).sum) ≤
      187 ^ blocks.length * product (blocks.map fun b => (choices b).length) := by
  induction blocks with
  | nil => simp [product]
  | cons b bs ih =>
    have first : ((choices b).map (factor bad b)).sum ≤ 187 * (choices b).length := by
      have := localSum bad b (choices b)
      have := h b (by simp)
      omega
    simp only [List.map_cons, product, List.length_cons, Nat.pow_succ]
    apply Nat.le_trans (Nat.mul_le_mul first (ih (fun a ha => h a (by simp [ha]))))
    exact Nat.le_of_eq (by ac_rfl)

theorem exactCharge (blocks : List β) (xs : List α) (hx : xs ∈ tuples choices blocks) :
    2 ^ defects bad blocks xs * weight (factor bad) blocks xs = 208 ^ blocks.length := by
  induction blocks generalizing xs with
  | nil =>
    simp [tuples] at hx
    subst xs
    rfl
  | cons b bs ih =>
    rw [tuples, List.mem_flatMap] at hx
    obtain ⟨x, _, hm⟩ := hx
    obtain ⟨ys, hy, rfl⟩ := List.mem_map.mp hm
    have step : 2 ^ (bad b x).toNat * factor bad b x = 208 := by
      cases eq : bad b x <;> simp [factor, eq]
    rw [defects, Nat.pow_add, weight, List.length_cons, Nat.pow_succ, ← ih ys hy]
    calc
      _ = (2 ^ defects bad bs ys * weight (factor bad) bs ys) *
          (2 ^ (bad b x).toNat * factor bad b x) := by ac_rfl
      _ = _ := by rw [step]

/-- Count all candidates touching at most k defective blocks, including choices
    that a repair might still fail to extend. The product counts all completions. -/
theorem fewDefects (blocks : List β) (k : Nat)
    (h : ∀ b ∈ blocks, 21 * (choices b).length ≤ 104 * ((choices b).filter (bad b)).length) :
    208 ^ blocks.length *
      ((tuples choices blocks).filter (fun xs => decide (defects bad blocks xs ≤ k))).length ≤
    2 ^ k * (187 ^ blocks.length * product (blocks.map fun b => (choices b).length)) := by
  have bound (ys : List (List α)) (hy : ∀ xs ∈ ys, xs ∈ tuples choices blocks) :
      208 ^ blocks.length * (ys.filter (fun xs => decide (defects bad blocks xs ≤ k))).length ≤
        2 ^ k * (ys.map (weight (factor bad) blocks)).sum := by
    induction ys with
    | nil => simp
    | cons x xs ih =>
      have tail := ih (fun a ha => hy a (by simp [ha]))
      have eq := exactCharge choices bad blocks x (hy x (by simp))
      simp only [List.map_cons, List.sum_cons, Nat.mul_add, List.filter_cons, decide_eq_true_eq]
      by_cases hx : defects bad blocks x ≤ k
      · have first := Nat.mul_le_mul_right (weight (factor bad) blocks x)
          (Nat.pow_le_pow_right (by decide : 0 < 2) hx)
        rw [eq] at first
        rw [if_pos hx, List.length_cons, Nat.mul_succ, Nat.add_comm]
        exact Nat.add_le_add first tail
      · rw [if_neg hx]
        exact Nat.le_trans tail (Nat.le_add_left _ _)
  have step := bound (tuples choices blocks) (fun _ hmem => hmem)
  rw [sumProduct] at step
  exact Nat.le_trans step (Nat.mul_le_mul_left _ (massBound choices bad blocks h))

theorem geometricRate : 2 * 187 ^ 10 < (208 : Nat) ^ 10 := by decide

#print axioms fewDefects
#print axioms geometricRate
end OddMatchingRepairs
