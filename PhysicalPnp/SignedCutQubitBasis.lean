import PhysicalPnp.SignedCutQubitCommon

/-!
Resolve the flag, then observe one fixed qubit basis. The reported sign may
be reversed according to the flag. This four-outcome measurement attains the
minimax error for all ten spindle pairs at once.
-/

namespace PhysicalPnp.SignedCutQubitCommon

open FlaggedQubit (Plane Effect UnitAxis dot polarTest negate_unit hubValue rimValue)
open SignedCutSpindle (Bond)
open SignedCutQubitSpindle (rim axis length target)
noncomputable section

def restrictFlag (g : Bool) (e : Effect) : Effect where
  bias f := if f=g then e.bias f else 0
  axis f := if f=g then e.axis f else (0,0)
  allowed f q unit := by
    by_cases eq : f=g
    · simpa only [if_pos eq] using e.allowed f q unit
    · simp [eq, dot]

def outcome (u : Plane) (unit : UnitAxis u) (g k : Bool) : Effect :=
  restrictFlag g (if k then polarTest u unit else polarTest (-u) (negate_unit unit))

def basisMeasurement (u : Plane) (unit : UnitAxis u) : Measurement (Bool × Bool) where
  effect o := outcome u unit o.1 o.2
  mass f := by cases f <;> norm_num [outcome, restrictFlag, polarTest, Fintype.sum_prod_type, Fintype.sum_bool]
  zsum f := by cases f <;> simp [outcome, restrictFlag, polarTest, Fintype.sum_prod_type, Fintype.sum_bool] <;> ring
  xsum f := by cases f <;> simp [outcome, restrictFlag, polarTest, Fintype.sum_prod_type, Fintype.sum_bool] <;> ring

def sign (k : Bool) : ℝ := if k then 1 else -1

theorem outcome_hub (u : Plane) (unit : UnitAxis u) (g k f : Bool) :
    hubValue (outcome u unit g k) f = if f=g then 1/2 else 0 := by
  cases k <;> rfl

theorem outcome_rim (u q : Plane) (unit : UnitAxis u) (g k : Bool) :
    rimValue (outcome u unit g k) q = (1 + sign k * dot u q)/4 := by
  cases g <;> cases k <;> simp [outcome, restrictFlag, polarTest, rimValue, sign, dot] <;> ring

theorem outcome_contrast (u v : Plane) (unit : UnitAxis u) (g k : Bool) :
    contrast (outcome u unit g k) v = sign k * dot u v / 2 := by
  cases g <;> cases k <;> simp [outcome, restrictFlag, polarTest, contrast, sign, dot] <;> ring

theorem basis_ratio (u : Plane) (unit : UnitAxis u) (i : Fin 3) :
    ratio (basisMeasurement u unit) i = |dot u (axis i)| := by
  simp only [ratio, basisMeasurement, Fintype.sum_prod_type, Fintype.sum_bool, outcome_contrast]
  simp [sign, abs_div]

theorem basis_hub_pair (u : Plane) (unit : UnitAxis u) :
    tv (basisMeasurement u unit) (.inr none) = 1 := by
  change (∑ o : Bool × Bool, |hubValue (outcome u unit o.1 o.2) false -
    hubValue (outcome u unit o.1 o.2) true|)/2 = 1
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, outcome_hub, abs_div]

private theorem spoke_term (u q : Plane) (unit : UnitAxis u) (hq : UnitAxis q) (f g k : Bool) :
    |hubValue (outcome u unit g k) f - rimValue (outcome u unit g k) q| =
      if f=g then 1/2 - (1 + sign k*dot u q)/4 else (1 + sign k*dot u q)/4 := by
  obtain ⟨lo,hi⟩ := abs_le.mp (FlaggedQubit.dot_bound unit hq)
  have range : 0 ≤ (1+sign k * dot u q)/4 ∧ (1+sign k * dot u q)/4 ≤ 1/2 := by
    cases k <;> simp [sign] <;> constructor <;> linarith
  rw [outcome_hub, outcome_rim]
  by_cases eq : f=g
  · simp only [if_pos eq, abs_of_nonneg (sub_nonneg.mpr range.2)]
  · simp only [if_neg eq, zero_sub, abs_neg, abs_of_nonneg range.1]

theorem basis_spoke (u : Plane) (unit : UnitAxis u) (f : Bool) (i : Fin 3) :
    tv (basisMeasurement u unit) (.inl (f,i)) = 1/2 := by
  change (∑ o : Bool × Bool, |hubValue (outcome u unit o.1 o.2) f -
    rimValue (outcome u unit o.1 o.2) (rim i)|)/2 = 1/2
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, spoke_term u _ unit (SignedCutQubitSpindle.rim_unit i)]
  cases f <;> simp [sign] <;> ring

def optimal : Measurement (Bool × Bool) := basisMeasurement (basis alpha beta) (basis_unit optimal_circle)

private theorem axis_zero (a b : ℝ) : dot (basis a b) (axis 0) = -(4*a+3*b)/5 := by
  change dot (basis a b) (1,0) = _
  simp [dot, basis]
  ring

private theorem axis_one (a b : ℝ) : dot (basis a b) (axis 1) = a := by
  change dot (basis a b) (-4/5,-3/5) = a
  unfold dot basis
  dsimp only
  ring

private theorem axis_two (a b : ℝ) : dot (basis a b) (axis 2) = b := by
  change dot (basis a b) (-3/5,4/5) = b
  unfold dot basis
  dsimp only
  ring

theorem optimal_hub_pair : tv optimal (.inr none) = 1 := basis_hub_pair _ _
theorem optimal_spoke (f : Bool) (i : Fin 3) : tv optimal (.inl (f,i)) = 1/2 := basis_spoke _ _ _ _

theorem optimal_zero : target (.inr (some 0)) - tv optimal (.inr (some 0)) = 2*delta-2/5 := by
  rw [rim_tv, optimal, basis_ratio, axis_zero]
  have pos : 0 < 4*alpha+3*beta := by linarith only [positive_axes.1, positive_axes.2]
  rw [abs_of_neg (by linarith : -(4*alpha+3*beta)/5 < 0)]
  change (2:ℝ)/2 - 2/2 * -(-(4*alpha+3*beta)/5) = 2*delta-2/5
  unfold alpha beta
  ring

theorem optimal_one : target (.inr (some 1)) - tv optimal (.inr (some 1)) = delta := by
  rw [rim_tv, optimal, basis_ratio, axis_one, abs_of_pos positive_axes.1]
  change (8/5:ℝ)/2 - (8/5)/2*alpha = delta
  unfold alpha
  ring

theorem optimal_two : target (.inr (some 2)) - tv optimal (.inr (some 2)) = delta := by
  rw [rim_tv, optimal, basis_ratio, axis_two, abs_of_pos positive_axes.2]
  change (6/5:ℝ)/2 - (6/5)/2*beta = delta
  unfold beta
  ring

theorem optimal_error (b : Bond 3) : |target b - tv optimal b| ≤ delta := by
  have lo := delta_range.1
  have hi := delta_range.2
  rcases b with ⟨f,i⟩ | (_ | i)
  · rw [optimal_spoke]
    change |(1:ℝ)/2-1/2| ≤ delta
    rw [sub_self, abs_zero]
    linarith
  · rw [optimal_hub_pair]
    change |(1:ℝ)-1| ≤ delta
    rw [sub_self, abs_zero]
    linarith
  · fin_cases i
    · change |target (.inr (some 0)) - tv optimal (.inr (some 0))| ≤ delta
      rw [optimal_zero]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · change |target (.inr (some 1)) - tv optimal (.inr (some 1))| ≤ delta
      rw [optimal_one, abs_of_pos (by linarith : 0 < delta)]
    · change |target (.inr (some 2)) - tv optimal (.inr (some 2))| ≤ delta
      rw [optimal_two, abs_of_pos (by linarith : 0 < delta)]

/-- Allowing a separate four-outcome basis choice for each requested pair
recovers its entire target distance. -/
theorem independently_attained (b : Bond 3) :
    ∃ M : Measurement (Bool × Bool), tv M b = target b := by
  rcases b with ⟨f,i⟩ | (_ | i)
  · exact ⟨optimal, optimal_spoke f i⟩
  · exact ⟨optimal, optimal_hub_pair⟩
  · let unit := SignedCutQubitSpindle.axis_unit i
    refine ⟨basisMeasurement (axis i) unit, ?_⟩
    have self : dot (axis i) (axis i) = 1 := by
      simpa only [dot, UnitAxis, sq] using unit
    rw [rim_tv, basis_ratio, self, abs_one, mul_one]
    rfl

/-- For a specified tolerance, some common finite outcome set suffices
exactly at and above the minimax value. Four outcomes always attain it. -/
theorem feasible_iff (eps : ℝ) :
    (∃ n : ℕ, ∃ M : Measurement (Fin n), ∀ b, |target b - tv M b| ≤ eps) ↔ delta ≤ eps := by
  constructor
  · rintro ⟨n,M,fits⟩
    rcases shared_loss M with h | h
    · exact (h.trans (le_abs_self _)).trans (fits _)
    · exact (h.trans (le_abs_self _)).trans (fits _)
  · intro h
    let eqv : Fin 4 ≃ Bool × Bool := Fintype.equivOfCardEq (by decide)
    let M : Measurement (Fin 4) := {
      effect := fun o => optimal.effect (eqv o)
      mass := fun f => (Equiv.sum_comp eqv _).trans (optimal.mass f)
      zsum := fun f => (Equiv.sum_comp eqv _).trans (optimal.zsum f)
      xsum := fun f => (Equiv.sum_comp eqv _).trans (optimal.xsum f) }
    refine ⟨4,M,fun b => ?_⟩
    have tv_eq : tv M b = tv optimal b := by
      unfold tv
      rw [← Equiv.sum_comp eqv (fun o => SignedCutQubitSpindle.bias (optimal.effect o) b)]
    rw [tv_eq]
    exact (optimal_error b).trans h

end
end PhysicalPnp.SignedCutQubitCommon
