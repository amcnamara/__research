import PhysicalPnp.GibbsPatterns
import PhysicalPnp.GibbsBarrier

/-! Count prescribed finite patterns under Gibbs weight. A bound on the
probability of avoiding each subset yields a lower-tail estimate even when
the blocks are correlated. The same event bound controls repeated observations
from equilibrium for a subinvariant Markov kernel. -/

namespace PhysicalPnp.GibbsDefectCounts

open GibbsPatterns
open scoped Classical

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]

def defects (P : I → Pattern V) (x : Spins V) : Finset I := by
  classical exact Finset.univ.filter (fun i => (P i).occurs x)

def clear (P : I → Pattern V) (x : Spins V) : Finset I := by
  classical exact Finset.univ.filter (fun i => ¬(P i).occurs x)

omit [Fintype V] [DecidableEq V] in
theorem count_partition (P : I → Pattern V) (x : Spins V) :
    (defects P x).card + (clear P x).card = Fintype.card I := by
  classical
  simpa only [defects,clear,Finset.card_univ] using
    Finset.filter_card_add_filter_neg_card_eq_card (fun i => (P i).occurs x) (s := Finset.univ)

omit [Fintype V] [DecidableEq V] in
private theorem clear_subsets (P : I → Pattern V) (x : Spins V) :
    ∑ U : Finset I, (if avoids P U x then (1 : ℝ) else 0) = 2^(clear P x).card := by
  classical
  have subsets : Finset.univ.filter (fun U : Finset I => avoids P U x) = (clear P x).powerset := by
    ext U
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_powerset]
    constructor
    · intro h i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,h i hi⟩
    · intro h i hi
      exact (Finset.mem_filter.mp (h hi)).2
  simp only [Finset.sum_boole,subsets,Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat]

/-- Count pairs consisting of a spin configuration and a subset of its clear blocks. -/
theorem subset_moment (E : Spins V → ℕ) (z : ℝ) (P : I → Pattern V) :
    ∑ x, z^(E x)*(2:ℝ)^(clear P x).card =
      ∑ U : Finset I, mass E z (avoids P U) := by
  classical
  calc
    _ = ∑ x, ∑ U : Finset I, if avoids P U x then z^(E x) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← clear_subsets P x,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro U _
      by_cases h : avoids P U x <;> simp [h]
    _ = _ := Finset.sum_comm

/-- If at most h of M patterns occur, at least M−h are clear.
Summing over all subsets of clear blocks gives an exponential moment bound. -/
theorem few (E : Spins V → ℕ) {z : ℝ} (positive : 0<z) (P : I → Pattern V) (q : ℝ)
    (bound : ∀ U : Finset I, mass E z (avoids P U) ≤ q^U.card * mass E z (fun _ => True)) (h : ℕ) :
    probability E z (fun x => (defects P x).card≤h) ≤
      2^h * ((1+q)/2)^(Fintype.card I) := by
  classical
  let M := Fintype.card I
  let Z := mass E z (fun _ => True)
  have moment : (∑ x, z^(E x)*(2:ℝ)^(clear P x).card) ≤ (1+q)^M * Z := by
    rw [subset_moment]
    apply (Finset.sum_le_sum (fun U _ => bound U)).trans_eq
    rw [← Finset.sum_mul]
    have binom := Fintype.sum_pow_mul_eq_add_pow I q (1 : ℝ)
    simp only [one_pow,mul_one,add_comm q 1] at binom
    rw [binom]
  have individual (x : Spins V) :
      (2:ℝ)^M * (if (defects P x).card≤h then z^(E x) else 0) ≤
        2^h * (z^(E x)*2^(clear P x).card) := by
    by_cases small : (defects P x).card≤h
    · rw [if_pos small]
      have indices : M≤h+(clear P x).card := by
        dsimp only [M]
        rw [← count_partition P x]
        exact Nat.add_le_add_right small _
      have power := pow_le_pow_right₀ (a := (2:ℝ)) (by norm_num) indices
      rw [pow_add] at power
      nlinarith only [mul_le_mul_of_nonneg_right power (pow_pos positive (E x)).le]
    · rw [if_neg small,mul_zero]
      positivity
  have weighed : (2:ℝ)^M * mass E z (fun x => (defects P x).card≤h) ≤ 2^h*((1+q)^M * Z) := by
    calc
      _ ≤ 2^h * ∑ x, z^(E x)*2^(clear P x).card := by
        simp only [mass,Finset.mul_sum]
        apply Finset.sum_le_sum
        intro x _
        by_cases hs : (defects P x).card≤h <;> simpa only [hs,if_true,if_false] using individual x
      _ ≤ _ := mul_le_mul_of_nonneg_left moment (by positivity)
  apply (div_le_iff₀ (total_pos E positive)).mpr
  change mass E z _ ≤ (2:ℝ)^h * ((1+q)/2)^M * Z
  rw [div_pow]
  apply (le_of_mul_le_mul_left (a := (2:ℝ)^M) _ (by positivity))
  calc
    _ ≤ _ := weighed
    _ = _ := by field_simp; ring

/-- From equilibrium, the chance of a visit in T steps is at most T+1 times
the one-sample probability. Consecutive observations may be dependent. -/
theorem stationary_hit {α : Type*} [Fintype α] (K : GibbsBarrier.Kernel α) (w : α → ℝ)
    (positive : ∀ x, 0≤w x) (sub : GibbsBarrier.Subinvariant K w) (goal : α → Prop)
    [DecidablePred goal] (t : ℕ) :
    GibbsBarrier.mass w (GibbsBarrier.hit K goal t) ≤
      (t+1 : ℝ) * GibbsBarrier.mass w (GibbsBarrier.mark goal) := by
  apply le_trans _ (GibbsBarrier.visit_mass K w sub goal t)
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (positive x)
  apply GibbsBarrier.hit_le_visits K (fun _ _ => True) (fun _ _ _ => trivial) x goal goal _ t
  intro n path _ _ last
  exact ⟨Fin.last n,last⟩

end

end PhysicalPnp.GibbsDefectCounts
