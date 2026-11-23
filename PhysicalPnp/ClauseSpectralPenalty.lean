import PhysicalPnp.ClauseSpectralCompleteness

/-! A nonnegative penalty certifies that a proposed filter vanishes at all
occupied violation counts above one. A zero penalty yields the exact model
count, including on unsatisfiable inputs. -/

namespace PhysicalPnp.ClauseSpectralPenalty

open LocalReferenceSpin (Formula)
open EqualityChainCut (violations)
open RationalNegativeDirection (Mat Vec quad)
open FilteredEnergyTrace (matrix value weight)
open ClauseSpectralCompleteness (modelCount)
open scoped Polynomial

theorem quad_scale (a : ℚ) (A : Mat n) (v : Vec n) : quad (fun i j => a*A i j) v = a*quad A v := by
  simp only [quad, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def cost (u : ℕ) : ℚ := (u:ℚ)*((u:ℚ)-1)

theorem cost_nonnegative (u : ℕ) : 0 ≤ cost u := by
  cases u with
  | zero => simp [cost]
  | succ u => simp [cost]; positivity

theorem cost_pos (u : ℕ) (large : 1<u) : 0 < cost u :=
  mul_pos (by exact_mod_cast (Nat.zero_lt_of_lt large)) (by exact_mod_cast sub_pos.mpr (show (1:ℚ)<u by exact_mod_cast large))

/-- This form uses the additional moment of order 2d+2. -/
def penalty (F : Formula n) (d : ℕ) : Mat (d+1) :=
  matrix d (ClauseSpectralSearch.cached d (fun k => ClauseSpectralSearch.raw F [] (k+1)))

theorem equation (F : Formula n) (d : ℕ) (c : Vec (d+1)) :
    quad (penalty F d) c = ∑ x, cost (violations F x)*(value c (violations F x))^2 := by
  let u := violations F
  let forms := fun x => matrix d (fun k => (u x:ℚ)^k)
  have shift (k : ℕ) : ClauseSpectralSearch.raw F [] (k+1) = ∑ x, (u x:ℚ) * (u x:ℚ)^k := by
    simp [ClauseSpectralSearch.raw_exact,WeightedAssignmentSearch.Extends,FilteredEnergyTrace.moment,u,pow_succ,mul_comm]
  have entry : penalty F d = fun i j => ∑ x, (u x:ℚ) * forms x i j := by
    unfold penalty
    rw [ClauseSpectralSearch.cached_matrix]
    funext i j
    simp only [matrix,shift,forms,mul_sub,Finset.sum_sub_distrib]
  rw [entry,FilteredEnergyTrace.sum_forms]
  apply Finset.sum_congr rfl
  intro x _
  rw [quad_scale,FilteredEnergyTrace.point]
  simp only [u,weight,cost]
  ring

theorem nonnegative (F : Formula n) (d : ℕ) (c : Vec (d+1)) : 0 ≤ quad (penalty F d) c := by
  rw [equation]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (cost_nonnegative _) (sq_nonneg _)

theorem zero_iff (F : Formula n) (d : ℕ) (c : Vec (d+1)) :
    quad (penalty F d) c=0 ↔ ∀ x, 1<violations F x → value c (violations F x)=0 := by
  rw [equation]
  constructor
  · intro zero x large
    have pos := cost_pos _ large
    have single := Finset.single_le_sum
      (s:=Finset.univ) (f:=fun y : Fin n→Bool => cost (violations F y)*(value c (violations F y))^2)
      (fun i _ => mul_nonneg (cost_nonnegative _) (sq_nonneg _)) (Finset.mem_univ x)
    rw [zero] at single
    by_contra nz
    exact (not_lt_of_ge single) (mul_pos pos (sq_pos_of_ne_zero nz))
  · intro roots
    apply Finset.sum_eq_zero
    intro x _
    rcases Nat.eq_zero_or_pos (violations F x) with none|pos
    · simp [cost,none]
    · by_cases one : violations F x=1
      · simp [cost,one]
      · simp [roots x (by omega)]

theorem at_origin (d : ℕ) (c : Vec (d+1)) : value c 0 = c 0 := by
  rw [value,Fin.sum_univ_succ]
  simp

theorem exact_count (F : Formula n) (d : ℕ) (c : Vec (d+1)) (unit : c 0=1)
    (zero : quad (penalty F d) c=0) : ClauseSpectralSearch.score F d c []=(modelCount F:ℚ) := by
  have vanishes := (zero_iff F d c).mp zero
  have one (x : Fin n→Bool) : weight c (violations F x) = if F.eval x=true then 1 else 0 := by
    by_cases none : violations F x=0
    · have sat := (EqualityChainCut.zero_violations F x).mp none
      simp [weight,none,at_origin,unit,sat]
    · have notSat : ¬ F.eval x=true := fun h => none ((EqualityChainCut.zero_violations F x).mpr h)
      rw [if_neg notSat]
      by_cases low : violations F x=1
      · simp [weight,low,notSat]
      · simp [weight,vanishes x (by omega),notSat]
  simp only [ClauseSpectralSearch.empty_score,one]
  rw [←Finset.sum_filter]
  simp [modelCount]

end PhysicalPnp.ClauseSpectralPenalty
