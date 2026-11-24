import PhysicalPnp.TourSwitchClauseFilter

/-! Independent fresh preparations of the maximally mixed register have a
quantifiable repetition cost even when the target frequency is read
perfectly. The count applies to that preparation and measurement. -/
namespace PhysicalPnp.TourSwitchClauseRouter

open Std.Sat

theorem at_least_one (p : ℝ) (hp : 0≤p) (small : p≤1) (T : ℕ) :
    1-(1-p)^T≤T*p := by
  induction T with
  | zero=>simp
  | succ T ih=>
    have bounded : (1-p)^T≤1 := pow_le_one₀ (sub_nonneg.mpr small) (by linarith)
    rw [pow_succ,Nat.cast_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr bounded) hp]

theorem mixed_probability (F : CNF (Fin n)) : 0≤mixedWeight F ∧ mixedWeight F≤1 := by
  rw [mixed_weight]
  have d : 1≤D F := (by decide : 1≤2).trans (site_count_two F)
  have counts : (models F).card≤2^n := by simpa using Finset.card_le_univ (models F)
  constructor
  · positivity
  · apply (div_le_one (by positivity)).2
    exact_mod_cast counts.trans (Nat.le_mul_of_pos_right _ d)

theorem independent_half (F : CNF (Fin n)) (unique : (models F).card=1) (T : ℕ)
    (success : (1:ℝ)/2≤1-(1-mixedWeight F)^T) : 2^n*D F≤2*T := by
  have prob:=mixed_probability F
  have bound:=success.trans (at_least_one _ prob.1 prob.2 T)
  rw [mixed_weight,unique,Nat.cast_one,←div_eq_mul_one_div] at bound
  have dpos : 0<(D F:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0<2) (site_count_two F))
  have expanded:=(le_div_iff₀ (show 0<(2:ℝ)^n*D F by positivity)).1 bound
  exact_mod_cast (show (2:ℝ)^n*D F≤2*T by linarith)

end PhysicalPnp.TourSwitchClauseRouter
