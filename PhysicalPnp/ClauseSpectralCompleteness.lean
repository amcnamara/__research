import PhysicalPnp.ClauseSpectralSearch
import Mathlib.Algebra.Polynomial.BigOperators

/-! How many energy levels guarantee successful spectral search? All occupied
levels above one can be annihilated with one factor each. This is a guarantee
on the ordinary clause algorithm; it is never given the set of levels. -/

namespace PhysicalPnp.ClauseSpectralCompleteness

open LocalReferenceSpin (Formula)
open ClauseSpectralSearch (witness polynomialScore)
open EqualityChainCut (violations)
open Polynomial
open scoped Polynomial

noncomputable def annihilator (levels : Finset ℕ) : ℚ[X] :=
  ∏ r ∈ levels, (X-C (r:ℚ))

theorem degree (levels : Finset ℕ) : (annihilator levels).natDegree = levels.card := by
  rw [annihilator,Polynomial.natDegree_prod_of_monic levels (fun r : ℕ => X-C (r:ℚ)) (fun r _ => Polynomial.monic_X_sub_C (r:ℚ))]
  simp only [Polynomial.natDegree_X_sub_C]
  simp

theorem at_level (levels : Finset ℕ) (r : ℕ) (inSet : r∈levels) :
    (annihilator levels).eval (r:ℚ)=0 := by
  simp only [annihilator,eval_prod,eval_sub,eval_X,eval_C]
  exact Finset.prod_eq_zero inSet (sub_self _)

theorem nonzero_at_zero (levels : Finset ℕ) (above : ∀ r∈levels,1<r) :
    (annihilator levels).eval 0 ≠ 0 := by
  simp only [annihilator,eval_prod,eval_sub,eval_X,eval_C,zero_sub,Finset.prod_ne_zero_iff,neg_ne_zero]
  intro r hr
  exact_mod_cast (Nat.ne_zero_of_lt (above r hr))

def Covers (F : Formula n) (levels : Finset ℕ) : Prop :=
  ∀ x, 1<violations F x → violations F x∈levels

theorem value (F : Formula n) (levels : Finset ℕ) (cover : Covers F levels) (x : Fin n → Bool) :
    (1-(violations F x:ℚ))*((annihilator levels).eval (violations F x:ℚ))^2 =
      if violations F x=0 then ((annihilator levels).eval 0)^2 else 0 := by
  by_cases zero : violations F x=0
  · simp [zero]
  by_cases one : violations F x=1
  · simp [one]
  · simp [zero,at_level levels _ (cover x (by omega))]

def modelCount (F : Formula n) : ℕ := (Finset.univ.filter (fun x : Fin n → Bool => F.eval x=true)).card

theorem exact_score (F : Formula n) (levels : Finset ℕ) (cover : Covers F levels) :
    polynomialScore F (annihilator levels) = (modelCount F : ℚ)*((annihilator levels).eval 0)^2 := by
  classical
  simp only [polynomialScore,value F levels cover,EqualityChainCut.zero_violations]
  rw [←Finset.sum_filter]
  simp [modelCount]

theorem count_pos (F : Formula n) : 0<modelCount F ↔ ∃ x,F.eval x=true := by
  simp [modelCount,Finset.card_pos,Finset.Nonempty]

theorem on_levels (F : Formula n) (d : ℕ) (levels : Finset ℕ) (size : levels.card≤d)
    (above : ∀ r∈levels,1<r) (cover : Covers F levels) :
    (∃ x,witness F d=some x) ↔ ∃ x,F.eval x=true := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨x,ClauseSpectralSearch.sound F d x h⟩
  · intro yes
    apply (ClauseSpectralSearch.recognizes F d).mpr
    refine ⟨annihilator levels,by simpa only [degree] using size,?_⟩
    rw [exact_score F levels cover]
    exact mul_pos (by exact_mod_cast (count_pos F).mpr yes) (sq_pos_of_ne_zero (nonzero_at_zero levels above))

theorem full (F : Formula n) :
    (∃ x,witness F (F.length-1)=some x) ↔ ∃ x,F.eval x=true := by
  apply on_levels F _ (Finset.Icc 2 F.length)
  · simp [Nat.card_Icc]
  · intro r h
    exact (Finset.mem_Icc.mp h).1
  · intro x high
    exact Finset.mem_Icc.mpr ⟨high,List.length_filter_le _ _⟩

end PhysicalPnp.ClauseSpectralCompleteness
