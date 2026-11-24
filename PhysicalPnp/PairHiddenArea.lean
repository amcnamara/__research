import PhysicalPnp.PairHiddenCapacity
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A conditional horizon-style bound on the area of the occupied physical
records. Each positive-mass configuration must represent a distinguishable
classical record in the entropy assumption. -/

namespace PhysicalPnp.PairHiddenArea

open PairGroundIdentifiability (Bits Law SamePairs uniform)

theorem area {V : Type*} [Fintype V] [DecidableEq V] (n : ℕ) (p : Bits (Fin n)→Law V ℝ)
    (flat : ∀m,SamePairs (p m) (uniform V ℝ)) (read : Bits V→Bits (Fin n))
    (correct : ∀m x,0<(p m).mass x → read x=m) (S : Finset (Bits V))
    (used : ∀m x,0<(p m).mass x → x∈S) (A planckArea : ℝ) (positive : 0<planckArea)
    (cap : Real.log (S.card:ℝ)≤A/(4*planckArea)) :
    ((n:ℝ)*Real.log 2+Real.log ((Fintype.card V:ℝ)+1))*(4*planckArea)≤A := by
  have count : (2:ℝ)^n*((Fintype.card V:ℝ)+1)≤(S.card:ℝ) := by
    exact_mod_cast PairHiddenCapacity.records n p flat read correct S used
  have logarithm := Real.log_le_log (show 0<(2:ℝ)^n*((Fintype.card V:ℝ)+1) by positivity) count
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at logarithm
  exact (le_div_iff₀ (show 0<4*planckArea by positivity)).mp (logarithm.trans cap)

end PhysicalPnp.PairHiddenArea
