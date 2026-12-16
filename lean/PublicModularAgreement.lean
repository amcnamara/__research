import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Ring

/-! Public predictor on one program and several successive requested bits.
X is a set of programs with a prescribed error vector. On X, a prediction
converted to a test of the requested truth only needs to work for the
true earlier transcript. We charge one low-degree factor per bit. -/

namespace PublicModularAgreement

open Finset Submodule
variable {K G X : Type} [Field K] [AddCommGroup G] {t : ℕ}

abbrev Word (t : ℕ) := Fin t → Bool

/-- The product tests the entire label despite arbitrary values of the factors
past the first discrepancy. -/
theorem firstDifference (Y : X → Word t) (P : Word t → Fin t → X → K)
    (ok : ∀ z i x, (∀ j, j < i → Y x j = z j) →
      P z i x = if Y x i = z i then 1 else 0) (z : Word t) (x : X) :
    (∏ i, P z i x) = if Y x = z then 1 else 0 := by
  split
  next e =>
    apply prod_eq_one
    intro i _
    rw [ok z i x (by simp [e]), e, if_pos rfl]
  next ne =>
    let S := univ.filter fun i => Y x i ≠ z i
    have hn : S.Nonempty := by
      by_contra absent
      exact ne (funext fun i => by
        by_contra wrong
        exact absent ⟨i, mem_filter.mpr ⟨mem_univ i, wrong⟩⟩)
    let i := S.min' hn
    have prev : ∀ j, j < i → Y x j = z j := by
      intro j smaller
      by_contra wrong
      exact (not_le_of_gt smaller) (min'_le S j (mem_filter.mpr ⟨mem_univ _, wrong⟩))
    have neq : Y x i ≠ z i := (mem_filter.mp (min'_mem S hn)).2
    exact prod_eq_zero (mem_univ i) ((ok z i x prev).trans (if_neg neq))

variable (χ : G → X → K) (deg : G → ℕ)

/-- Start at a representative exponent and multiply by one polynomial per
tested label. Each multiplication moves the spectrum by at most d. -/
theorem shiftProduct (mul : ∀ a b, χ (a+b) = χ a * χ b)
    (zero : deg 0 = 0) (add : ∀ a b, deg (a+b) ≤ deg a + deg b)
    (d : ℕ) (P : Fin t → X → K)
    (low : ∀ i, P i ∈ span K (χ '' {g | deg g ≤ d}))
    (T : Finset G) (s : Finset (Fin t)) (b : G)
    (room : ∀ a, deg a ≤ s.card*d → b+a ∈ T) :
    χ b * (∏ i ∈ s, P i) ∈ span K (Set.range (fun g : T => χ g.val)) := by
  induction s using Finset.induction_on generalizing b with
  | empty =>
    have hb : b ∈ T := by simpa using room 0 (by simp [zero])
    simp only [prod_empty, mul_one]
    exact subset_span ⟨⟨b, hb⟩, rfl⟩
  | @insert i s hi ih =>
    rw [card_insert_of_not_mem hi] at room
    rw [prod_insert hi]
    have ext (v : X → K) (hv : v ∈ span K (χ '' {g | deg g ≤ d})) :
        χ b * (v * ∏ j ∈ s, P j) ∈ span K (Set.range (fun g : T => χ g.val)) := by
      induction hv using Submodule.span_induction with
      | mem v h =>
        obtain ⟨a, ha, rfl⟩ := h
        change deg a ≤ d at ha
        rw [← mul_assoc, ← mul]
        refine ih (b+a) fun c hc => ?_
        rw [add_assoc]
        apply room
        exact (add a c).trans ((Nat.add_le_add ha hc).trans (by rw [Nat.succ_mul, add_comm]))
      | zero => simp
      | add f g _ _ hf hg =>
        rw [add_mul, mul_add]
        exact add_mem hf hg
      | smul r f _ hf =>
        rw [smul_mul_assoc, mul_smul_comm]
        exact smul_mem _ r hf
    exact ext _ (low i)

/-- A shared input's entire agreement set is no larger than the allowed
spectral shadow. The full-span and representative hypotheses are where
orthogonality and the block sums enter the application. -/
theorem simultaneous [Fintype X] (mul : ∀ a b, χ (a+b) = χ a * χ b)
    (full : span K (Set.range χ) = ⊤)
    (zero : deg 0 = 0) (add : ∀ a b, deg (a+b) ≤ deg a + deg b)
    (d : ℕ) (Y : X → Word t) (P : Word t → Fin t → X → K)
    (low : ∀ z i, P z i ∈ span K (χ '' {g | deg g ≤ d}))
    (ok : ∀ z i x, (∀ j, j < i → Y x j = z j) →
      P z i x = if Y x i = z i then 1 else 0)
    (T : Finset G)
    (move : ∀ a, ∃ b : G, ∃ w : Word t → K,
      (∀ x, χ a x = χ b x * w (Y x)) ∧ ∀ c, deg c ≤ t*d → b+c ∈ T) :
    Fintype.card X ≤ T.card := by
  classical
  let v := fun g : T => χ g.val
  have eq : span K (Set.range v) = ⊤ := by
    apply top_unique
    rw [← full]
    apply span_le.mpr
    rintro _ ⟨a, rfl⟩
    obtain ⟨b, w, hw, room⟩ := move a
    have eq : χ a = ∑ z, w z • (χ b * ∏ i, P z i) := by
      funext x
      rw [hw x, sum_apply]
      simp only [Pi.smul_apply, Pi.mul_apply, prod_apply, firstDifference Y P ok, smul_eq_mul]
      simp [mul_comm]
    rw [eq]
    apply sum_mem
    intro z _
    apply smul_mem
    exact shiftProduct χ deg mul zero add d (P z) (low z) T univ b (by simpa)
  have h := finrank_le_of_span_eq_top eq
  simpa only [Module.finrank_pi, Fintype.card_coe] using h

#print axioms firstDifference
#print axioms shiftProduct
#print axioms simultaneous

end PublicModularAgreement
