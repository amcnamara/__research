import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
A single consistent deterministic record from approximate witnesses.

For analysis, keep the exact clipped counts from the proposed sampler.
They yield draw i r, whether or not the census threshold accepts that
random tape r. Allow all legal undercounts as offers. The checker can
look for *any* bad pair of offered values on a pair of independent tapes.
Neither consistency nor existence of offers everywhere is assumed.
-/
namespace FrozenSampler
open Finset
open scoped Classical

noncomputable def miss (p : Prop) : ℕ := if p then 0 else 1

variable {Ω I V : Type} [Fintype Ω]

noncomputable def cost (p : Ω → Prop) := ∑ u, miss (p u)
noncomputable def cost₂ (p : Ω → Ω → Prop) := ∑ u, ∑ v, miss (p u v)

local notation "M" => Fintype.card Ω

theorem averaged (p : Ω → Ω → Prop)
    (h : 4 * cost₂ p < M * M) : ∃ u, 4 * cost (p u) < M := by
  by_contra fail
  have low : ∀ u, M ≤ 4 * cost (p u) :=
    fun u => Nat.le_of_not_lt fun less => fail ⟨u, less⟩
  have hh := Finset.sum_le_sum (s := univ) (fun u _ => low u)
  rw [← Finset.mul_sum] at hh
  simp only [sum_const, card_univ, nsmul_eq_mul] at hh
  exact (not_le.mpr h) hh

theorem union_three (p q : Ω → Prop) (r : Ω → Ω → Prop)
    (cover : ∀ u v, p u → q v → r u v → False) :
    M * M ≤ M * cost p + M * cost q + cost₂ r := by
  have pt : ∀ u v, 1 ≤ miss (p u) + miss (q v) + miss (r u v) := by
    intro u v
    unfold miss
    split <;> split <;> split <;> first | omega | exact (cover u v (by assumption)
      (by assumption) (by assumption)).elim
  have h := Finset.sum_le_sum (s := univ) (fun u _ =>
    Finset.sum_le_sum (s := univ) (fun v _ => pt u v))
  simp only [Finset.sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum] at h
  exact h

/-- A universal check on all offers gives an average bound on the true-count draws. -/
theorem draws (x y : Ω → V) (a b : Ω → V → Prop) (r : V → V → Prop)
    (ha : 32 * cost (fun u => a u (x u)) ≤ M)
    (hb : 32 * cost (fun u => b u (y u)) ≤ M)
    (pair : 8 * cost₂ (fun u v => ∀ s t, a u s → b v t → r s t) < M * M) :
    4 * cost₂ (fun u v => r (x u) (y v)) < M * M := by
  let ok := fun u v => ∀ s t, a u s → b v t → r s t
  have pt : ∀ u v, miss (r (x u) (y v)) ≤
      miss (a u (x u)) + miss (b v (y v)) + miss (ok u v) := by
    intro u v
    by_cases h : r (x u) (y v)
    · simp [miss, h]
    · by_cases h₁ : a u (x u)
      · by_cases h₂ : b v (y v)
        · have h₃ : ¬ ok u v := fun f => h (f _ _ h₁ h₂)
          simp [miss, h, h₁, h₂, h₃]
        · simp [miss, h, h₁, h₂]
      · simp [miss, h, h₁]; omega
  have bd : cost₂ (fun u v => r (x u) (y v)) ≤
      M * cost (fun u => a u (x u)) + M * cost (fun u => b u (y u)) + cost₂ ok := by
    have hh := Finset.sum_le_sum (s := univ) (fun u _ =>
      Finset.sum_le_sum (s := univ) (fun v _ => pt u v))
    simp only [Finset.sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      ← Finset.mul_sum] at hh
    exact hh
  have hx := Nat.mul_le_mul_left M ha
  have hy := Nat.mul_le_mul_left M hb
  rw [mul_left_comm M 32] at hx hy
  change 8 * cost₂ ok < M * M at pair
  omega

/-- No payment proportional to the number of rows. -/
theorem consistent (draw : I → Ω → V) (offer : I → Ω → V → Prop)
    (test : I → I → V → V → Prop)
    (diag : ∀ i x y, test i i x y → x = y)
    (available : ∀ i, 32 * cost (fun u => offer i u (draw i u)) ≤ M)
    (check : ∀ i j, 8 * cost₂ (fun u v =>
       ∀ x y, offer i u x → offer j v y → test i j x y) < M * M) :
    ∃ w : I → V, ∀ i j, test i j (w i) (w j) := by
  have bound (i j : I) := draws (draw i) (draw j) (offer i) (offer j) (test i j)
    (available i) (available j) (check i j)
  have centre (i : I) : ∃ u, 4 * cost (fun v => test i i (draw i u) (draw i v)) < M :=
    averaged _ (bound i i)
  let a (i : I) := Classical.choose (centre i)
  refine ⟨fun i => draw i (a i), ?_⟩
  intro i j
  by_contra bad
  have all := union_three (fun u => test i i (draw i (a i)) (draw i u))
    (fun v => test j j (draw j (a j)) (draw j v))
    (fun u v => test i j (draw i u) (draw j v)) (by
      intro u v hu hv huv
      exact bad (by dsimp only; rw [diag _ _ _ hu, diag _ _ _ hv]; exact huv))
  have up (k : I) : 4 * (M * cost (fun v => test k k (draw k (a k)) (draw k v))) ≤ M * M := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt (Classical.choose_spec (centre k)))
  have hi := up i
  have hj := up j
  have hp := bound i j
  omega

#print axioms averaged
#print axioms union_three
#print axioms draws
#print axioms consistent
end FrozenSampler
