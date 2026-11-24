import PhysicalPnp.DetectorPlacementQuench

/-! A dyadic choice of the cold occupancy gives ordinary finite fair-bit
decisions in every reachable cold row. The inverse temperature and the
number of site updates are bounded on original binary files. -/
namespace PhysicalPnp.DetectorPlacement.Quench

open Std.Sat Cooling

noncomputable section

/-- At this setting a desired sign is occupied with probability 1−1/d. -/
def calibration (F : CNF (Fin n)) (d : ℕ) := ((padded F).length:ℝ)*Real.log ((d:ℝ)-1)

theorem calibration_nonneg (F : CNF (Fin n)) (d : ℕ) (hd : 2≤d) : 0≤calibration F d :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (show (1:ℤ)≤(d:ℤ)-1 by omega)))

theorem calibrated_factor (F : CNF (Fin n)) (d : ℕ) (hd : 2≤d) :
    factor F (calibration F d)=1/((d:ℝ)-1) := by
  have M : ((padded F).length:ℝ)≠0 := by exact_mod_cast (List.length_pos_iff.mpr (padded_ne_nil F)).ne'
  have h : 0<(d:ℝ)-1 := by exact_mod_cast (show (0:ℤ)<(d:ℤ)-1 by omega)
  rw [factor,calibration,show -(((padded F).length:ℝ)*Real.log ((d:ℝ)-1))/(padded F).length =
    -Real.log ((d:ℝ)-1) by field_simp; ring]
  simp [Real.exp_neg,Real.exp_log h]

theorem calibrated_occupancy (F : CNF (Fin n)) (d : ℕ) (hd : 2≤d) :
    occupancy F (calibration F d)=1-1/(d:ℝ) := by
  have h : 0<(d:ℝ)-1 := by exact_mod_cast (show (0:ℤ)<(d:ℤ)-1 by omega)
  have positive : 0<(d:ℝ) := by linarith
  rw [occupancy,calibrated_factor F d hd]
  field_simp

theorem calibrated_hit (F : CNF (Fin n)) (d : ℕ) (hd : 2≤d) (w : Fin n→Bool) :
    Locality.scheduleHit F (schedule F (calibration F d) w)=
      if F.eval w then (1-1/(d:ℝ))^n else 0 := by
  rw [schedule_hit F _ (calibration_nonneg F d hd),calibrated_occupancy F d hd]

theorem thermal_loss (F : CNF (Fin n)) (d : ℕ) (hd : 2≤d) (w : Fin n→Bool) (sat : F.eval w=true) :
    1-(n:ℝ)/d ≤ Locality.scheduleHit F (schedule F (calibration F d) w) := by
  rw [calibrated_hit F d hd w,if_pos sat]
  have two : (2:ℝ)≤d := by exact_mod_cast hd
  have small : 1/(d:ℝ)≤1 := (div_le_one (by linarith : (0:ℝ)<d)).mpr (by linarith)
  convert one_add_mul_sub_le_pow (a:=1-1/(d:ℝ)) (by linarith) n using 1; ring

def bits (n : ℕ) := (2*(n+1)).log2+1
def levels (n : ℕ) := 2^bits n

theorem levels_spec (n : ℕ) : 2*(n+1)<levels n ∧ levels n≤4*(n+1) := by
  constructor
  · exact Nat.lt_log2_self
  · have pos : 2*(n+1)≠0 := by positivity
    have h := Nat.log2_self_le pos
    unfold levels bits
    rw [pow_succ]
    omega

theorem half_iff (F : CNF (Fin n)) (w : Fin n→Bool) :
    1/2 ≤ Locality.scheduleHit F (schedule F (calibration F (levels n)) w) ↔ F.eval w=true := by
  have lev := (levels_spec n).1
  have hd : 2≤levels n := by omega
  by_cases sat : F.eval w=true
  · have enough : 2*(n:ℝ)≤levels n := by exact_mod_cast (show 2*n≤levels n by omega)
    have pos : 0<(levels n:ℝ) := by exact_mod_cast (show 0<levels n by omega)
    have frac : (n:ℝ)/levels n ≤ 1/2 := (div_le_iff₀ pos).mpr (by linarith)
    have high := thermal_loss F _ hd w sat
    simp only [sat,iff_true]
    linarith
  · simp [sat,calibrated_hit F (levels n) hd]

theorem raw_resources (v : Word) (p : SpectralRawFormula.Packed) (parsed : SpectralRawFormula.parse v=some p)
    (w : Fin p.names.length→Bool) :
    (schedule p.formula (calibration p.formula (levels p.names.length)) w).length≤2*v.length+1 ∧
    bits p.names.length≤(2*(v.length+1)).log2+1 ∧
    calibration p.formula (levels p.names.length)≤
      (4*(v.length:ℝ)+2)*Real.log (4*((v.length:ℝ)+1)) := by
  let n := p.names.length
  have sites := (raw_pulses v p parsed).2
  simp only [Site,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at sites
  have vars : n≤v.length := by dsimp [n]; omega
  have pulses : ((padded p.formula).length:ℝ)≤4*(v.length:ℝ)+2 := by exact_mod_cast (raw_pulses v p parsed).1
  have lev := levels_spec n
  have h : 2≤levels n := by omega
  have d : (2:ℝ)≤levels n := by exact_mod_cast h
  have lbound : (levels n : ℝ)≤4*((v.length:ℝ)+1) := by
    exact_mod_cast lev.2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right vars 1))
  have logs : (2*(n+1)).log2 ≤ (2*(v.length+1)).log2 := (Nat.le_log2 (by positivity)).2
    ((Nat.log2_self_le (by positivity)).trans (by omega))
  refine ⟨by rw [stages]; change 2*n+1≤_; omega, Nat.add_le_add_right logs _,?_⟩
  apply mul_le_mul pulses (Real.log_le_log (by linarith) (by linarith)) (Real.log_nonneg (by linarith))
    (by positivity)

theorem hundred (F : CNF (Fin 100)) (w : Fin 100→Bool) (sat : F.eval w=true) :
    (bits 100=8) ∧ ((2:ℝ)/3 < Locality.scheduleHit F (schedule F (calibration F 256) w)) ∧
    (Locality.scheduleHit F (schedule F (calibration F 128) w) < 1/2) := by
  rw [calibrated_hit F 256 (by decide),calibrated_hit F 128 (by decide),if_pos sat,if_pos sat]
  have lo := (Nat.le_log2 (by decide : 202≠0)).2 (by decide : 2^7≤202)
  have hi := (Nat.log2_lt (by decide : 202≠0)).2 (by decide : 202<2^8)
  exact ⟨by change (202:ℕ).log2+1=8; omega,by norm_num,by norm_num⟩

end
end PhysicalPnp.DetectorPlacement.Quench
