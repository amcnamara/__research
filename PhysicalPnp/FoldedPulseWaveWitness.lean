import PhysicalPnp.FoldedPulseGroundDecision
import PhysicalPnp.FoldedPulseKinetic

/-! Extract an ordinary Boolean witness from the position of a prepared
low-energy wave. A set of Born mass at least one third tolerates a closed
spatial error 1/(16·4^n), including deterministic dyadic quantization. -/
namespace PhysicalPnp.FoldedSAT.Pulse

open RobustWitness (Formula)
open MeasureTheory Set
open IntervalVariationalEnergy (State)
open RobustRibbon (Interval)

def bins (n : ℕ) : ℕ := 16*4^n
def measuredWord (n : ℕ) (j : ℕ) : Vector Bool n :=
  Evaluator.Certificate.decoded n (bins n) j

def checkBin (w : Word) (j : ℕ) : Bool :=
  let b := RobustWitness.load w
  b.source.eval (measuredWord b.names j).get

theorem check_sound (w : Word) (j : ℕ) (hit : checkBin w j = true) : HistoryCNF.BinarySAT w :=
  (RobustWitness.load_sat w).mp ⟨_,hit⟩

noncomputable section

private theorem coordinate_dist (s : Fin n → Bool) (x y : ℝ) :
    |Focus.coordinate n s x-Focus.coordinate n s y| = 4^n*|x-y| := by
  induction n generalizing x y with
  | zero => simp [Focus.coordinate]
  | succ n ih =>
    rw [Focus.coordinate,Focus.coordinate,ih]
    have expand (b : Bool) : |Focus.forward b x-Focus.forward b y| = 4*|x-y| := by
      cases b
      · change |4*x-4*y| = _
        rw [←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
      · change |4*(1-x)-4*(1-y)| = _
        rw [←mul_sub,show 1-x-(1-y) = -(x-y) by ring,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<4)]
    rw [expand,pow_succ]
    ring

theorem decode_near (F : Formula n) (x : Interval) (bright : 1/4 ≤ value F x.val)
    {y : ℝ} (error : |y-x.val| ≤ 1/(16*4^n)) :
    F.eval (RobustWitness.decode (values n y)) = true := by
  have lit : 0 < value F x.val := lt_of_lt_of_le (by norm_num) bright
  obtain ⟨s,t,h,yes,hpos⟩ := (positive_iff F x).mp lit
  rw [←h,on_pack,yes,if_pos rfl] at bright
  have both : 1/4 ≤ min (2*t.val) (2*(1-t.val)) := by
    rcases le_max_iff.mp bright with no | keep
    · norm_num at no
    · exact keep
  obtain ⟨lo,hi⟩ := le_min_iff.mp both
  have dx := mul_le_mul_of_nonneg_left error (by positivity : 0 ≤ (4:ℝ)^n)
  rw [←coordinate_dist,←h,Focus.forward_pack] at dx
  have cal : (4:ℝ)^n * (1/(16*4^n)) = 1/16 := by field_simp; ring
  rw [cal] at dx
  obtain ⟨a,b⟩ := abs_le.mp dx
  have inside : Focus.coordinate n s y ∈ Icc 0 1 := ⟨by linarith,by linarith⟩
  have packed := Focus.pack_forward s y inside
  have digits := (itinerary s ⟨_,inside⟩).1
  rw [packed] at digits
  rw [digits]
  convert yes using 2
  funext i
  cases eq : s i <;> norm_num [RobustWitness.decode,RobustWitness.corner,eq]

def bin (n : ℕ) (x : Interval) : ℕ := ⌊(bins n:ℝ)*x.val⌋₊

theorem bin_le (n : ℕ) (x : Interval) : bin n x ≤ bins n := by
  have d : (0:ℝ) ≤ (bins n:ℝ) := Nat.cast_nonneg _
  have hi := (Nat.floor_le (mul_nonneg d x.2.1)).trans (mul_le_mul_of_nonneg_left x.2.2 d)
  simpa only [mul_one,Nat.cast_le] using hi

theorem bin_error (n : ℕ) (x : Interval) :
    |(bin n x:ℝ)/(bins n:ℝ)-x.val| ≤ 1/(16*4^n) := by
  have d : (0:ℝ) < (bins n:ℝ) := by dsimp [bins]; positivity
  have lo := Nat.floor_le (mul_nonneg d.le x.2.1)
  have hi := Nat.lt_floor_add_one ((bins n:ℝ)*x.val)
  change ((bin n x:ℝ) ≤ (bins n:ℝ)*x.val) at lo
  change (bins n:ℝ)*x.val < (bin n x:ℝ)+1 at hi
  have t : (bins n:ℝ) = 16*4^n := by simp [bins]
  rw [←t]
  have upper : (bin n x:ℝ)/(bins n:ℝ) ≤ x.val := (div_le_iff₀ d).mpr (by linarith)
  have lower : x.val ≤ ((bin n x:ℝ)+1)/(bins n:ℝ) := (le_div_iff₀ d).mpr (by linarith)
  rw [add_div] at lower
  exact abs_le.mpr ⟨by linarith,by linarith [one_div_pos.mpr d]⟩

theorem measured_witness (F : Formula n) (x : Interval) (bright : 1/4 ≤ value F x.val) :
    F.eval (measuredWord n (bin n x)).get = true := by
  have hd : 0 < (bins n:ℤ) := by dsimp [bins]; positivity
  rw [measuredWord,Evaluator.Certificate.decoded_eq _ hd]
  apply decode_near F x bright
  simpa [Evaluator.Fixed.ratio] using bin_error n x

def highSet (F : Formula n) := {x : ℝ | 1/4 ≤ value F x}
def highMass (F : Formula n) (s : State) : ℝ :=
  ∫ x in (0:ℝ)..1, (highSet F).indicator (fun y => ‖s.amplitude y‖^2) x

theorem high_mass (F : Formula n) (s : State) (prepared : 1/2 ≤ coupling F s.amplitude) :
    1/3 ≤ highMass F s := by
  let density (x : ℝ) := ‖s.amplitude x‖^2
  have c : Continuous density := s.smooth.continuous.norm.pow 2
  have i := c.intervalIntegrable (μ:=volume) 0 1
  have measurable : MeasurableSet (highSet F) :=
    (isClosed_le continuous_const (continuous_value F)).measurableSet
  have restricted : IntervalIntegrable ((highSet F).indicator density) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (i.1.indicator measurable)
  have inequality : coupling F s.amplitude ≤ (1/4)*1 + (3/4)*highMass F s := by
    calc
      _ ≤ ∫ x in (0:ℝ)..1, (1/4)*density x + (3/4)*(highSet F).indicator density x := by
        apply intervalIntegral.integral_mono_on zero_le_one
          (((continuous_value F).mul c).intervalIntegrable 0 1) ((i.const_mul _).add (restricted.const_mul _))
        intro x _
        by_cases h : x ∈ highSet F
        · rw [indicator_of_mem h]
          have top := mul_le_mul_of_nonneg_right (bounds F x).2 (sq_nonneg ‖s.amplitude x‖)
          change value F x*density x ≤ (1/4)*density x + (3/4)*density x
          linarith only [show value F x*density x ≤ 1*density x from top]
        · rw [indicator_of_not_mem h]
          have small : value F x < 1/4 := lt_of_not_ge h
          simpa only [mul_zero,add_zero] using mul_le_mul_of_nonneg_right small.le (sq_nonneg ‖s.amplitude x‖)
      _ = _ := by
        rw [intervalIntegral.integral_add (i.const_mul _) (restricted.const_mul _),
          intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
        rw [show (∫ x in (0:ℝ)..1, density x) = 1 from s.normalized]
        rfl
  linarith

theorem from_low_energy (F : Formula n) (s : State)
    (low : IntervalVariationalEnergy.trial (dispersion n) (value F) s ≤ -(1/2)) :
    1/3 ≤ highMass F s ∧ ∀ x : Interval, x.val ∈ highSet F → F.eval (measuredWord n (bin n x)).get = true := by
  refine ⟨high_mass F s ?_,measured_witness F⟩
  change dispersion n*UnitIntervalKinetic.energy (deriv s.amplitude)-coupling F s.amplitude ≤ -(1/2) at low
  linarith [mul_nonneg (dispersion_pos n).le (UnitIntervalKinetic.energy_nonneg (deriv s.amplitude))]

theorem raw_sample (w : Word) (s : State)
    (low : IntervalVariationalEnergy.trial (dispersion (RobustWitness.load w).names)
      (value (RobustWitness.load w).source) s ≤ -(1/2)) :
    let b := RobustWitness.load w
    1/3 ≤ highMass b.source s ∧
      ∀ x : Interval, x.val ∈ highSet b.source → bin b.names x ≤ bins b.names ∧ checkBin w (bin b.names x) = true := by
  obtain ⟨weight,recover⟩ := from_low_energy _ s low
  exact ⟨weight,fun x h => ⟨bin_le _ x,recover x h⟩⟩

end
end PhysicalPnp.FoldedSAT.Pulse
