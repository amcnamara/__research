import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/- At a fixed choice of distinct query slots the assigned operator
product is fixed by the map from slots to labels. Its scalar coefficient
after averaging over independent signs is this sign sum divided by the
number of signings. No operators are reordered. -/
namespace LateQuantumWordScale

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def sign (b : Bool) : ℤ := if b then -1 else 1

def weight (f : ι → ι) (s : ι → Bool) : ℤ :=
  (∏ i, sign (s i)) * ∏ i, sign (s (f i))

theorem bijective (f : ι → ι) (hf : Function.Bijective f) :
    ∑ s, weight f s = (Fintype.card (ι → Bool) : ℤ) := by
  have one (s : ι → Bool) : weight f s = 1 := by
    have h : ∏ i, sign (s (f i)) = ∏ i, sign (s i) :=
      Equiv.prod_comp (Equiv.ofBijective f hf) (fun i => sign (s i))
    rw [weight, h, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun i _ => by cases s i <;> decide)
  simp [one]

def toggle (a : ι) (s : ι → Bool) (i : ι) : Bool :=
  if i = a then !s i else s i

def flip (a : ι) : (ι → Bool) ≃ (ι → Bool) where
  toFun := toggle a
  invFun := toggle a
  left_inv s := by funext i; by_cases h : i = a <;> simp [toggle, h]
  right_inv s := by funext i; by_cases h : i = a <;> simp [toggle, h]

theorem missing (f : ι → ι) (hf : ¬Function.Bijective f) :
    ∑ s, weight f s = 0 := by
  have h : ∃ a, ∀ j, f j ≠ a := by
    by_contra h
    have sur : Function.Surjective f := by
      intro a
      by_contra ha
      exact h ⟨a, fun j hj => ha ⟨j,hj⟩⟩
    exact hf ⟨Finite.injective_iff_surjective.mpr sur, sur⟩
  obtain ⟨a,ha⟩ := h
  have neg (s : ι → Bool) : weight f (flip a s) = -weight f s := by
    change weight f (toggle a s) = _
    have tail : ∏ i, sign (toggle a s (f i)) = ∏ i, sign (s (f i)) := by
      exact Finset.prod_congr rfl (fun i _ => by simp [toggle, ha i])
    have rest : ∏ i ∈ Finset.univ.erase a, sign (toggle a s i)
              = ∏ i ∈ Finset.univ.erase a, sign (s i) := by
      exact Finset.prod_congr rfl (fun i hi => by
        simp [toggle, (Finset.mem_erase.mp hi).1])
    have first : sign (toggle a s a) = -sign (s a) := by
      simp only [toggle, if_pos rfl]
      cases s a <;> decide
    rw [weight, weight, tail,
      ← Finset.mul_prod_erase _ (fun i => sign (toggle a s i)) (Finset.mem_univ a),
      ← Finset.mul_prod_erase _ (fun i => sign (s i)) (Finset.mem_univ a),
      first, rest, neg_mul, neg_mul]
  have same := Equiv.sum_comp (flip a) (weight f)
  simp only [neg, Finset.sum_neg_distrib] at same
  linarith

#print axioms bijective
#print axioms missing

end LateQuantumWordScale
