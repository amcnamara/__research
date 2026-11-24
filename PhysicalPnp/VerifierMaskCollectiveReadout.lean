import PhysicalPnp.VerifierMaskFlagMeasurement
import PhysicalPnp.VerifierMaskFlagDensity
import PhysicalPnp.VerifierMaskHornPaddingMassNative

/-! A quiet physical file of the same raw length and the actual output flag
of the native, answer-preserving encoding. Even a joint quantum effect on
all separately retained flags obeys the exponential readout lower bound. -/
namespace PhysicalPnp.VerifierMaskCollectiveReadout

open VerifierMaskFlagMeasurement (Transcript probability qubit)
open VerifierMaskFlagDensity (matrix matrix_eq)
open VerifierMaskSlotSuperposition (born positive_iff)
open VerifierMaskHornRepeat (pad)
open FixedSearchFingerprint (Effect)
open private frame from PhysicalPnp.HistoryCNF

def quiet (n : ℕ) : Word := List.replicate n true

@[simp] theorem quiet_length (n : ℕ) : (quiet n).length=n := List.length_replicate ..

private theorem terminated (R : BinarySATRaw.Formula) : false∈BinarySATRaw.code R := by
  induction R with
  | nil => simp [BinarySATRaw.code,frame]
  | cons c cs ih => exact List.mem_cons_of_mem _ (List.mem_append_right _ ih)

theorem quiet_rejects (n : ℕ) : HistoryCNF.binarySATLanguage (quiet n)=false := by
  apply Bool.eq_false_iff.mpr
  intro sat
  obtain ⟨F,parsed,_⟩ := (HistoryCNF.binarySATLanguage_correct _).mp sat
  obtain ⟨R,spelled,_⟩ := (BinarySATRaw.parse_iff ..).mp parsed
  have bad : false∈quiet n := by rw [spelled]; exact terminated R
  simp [quiet] at bad

theorem quiet_state (n : ℕ) : matrix (quiet n)=qubit 0 := by
  have nonpos : ¬0<born (quiet n) := by
    intro pos
    exact Bool.false_ne_true ((quiet_rejects n).symm.trans ((positive_iff _).mp pos))
  have rate:=le_antisymm (le_of_not_gt nonpos) (VerifierMaskPhysicalWindow.physical_rate _).1
  rw [matrix_eq,rate]
  rfl

theorem collective_window (y : Word) (allowed : VerifierMaskPhysicalWindow.Window y) (E : Effect (Transcript q))
    (quiet_ok : probability E (matrix (quiet y.length))≤1/3)
    (yes_ok : 2/3≤probability E (matrix y)) : (8/3:ℝ)^(y.length/15)≤2*q := by
  rw [quiet_state] at quiet_ok
  rw [matrix_eq] at yes_ok
  exact VerifierMaskFlagMeasurement.window_lower y allowed E quiet_ok yes_ok

/-- On the native image the copied name gives a stronger rate than the
general physical promise. A common effect may depend on the shared length. -/
theorem native_lower (x : Word) (E : Effect (Transcript q))
    (quiet_ok : probability E (matrix (quiet (pad x).length))≤1/3)
    (yes_ok : 2/3≤probability E (matrix (pad x))) : (16/3:ℝ)^x.length≤4*q := by
  obtain ⟨t,eq⟩:=VerifierMaskFlagMeasurement.classical_equivalent E
  rw [quiet_state] at quiet_ok
  rw [matrix_eq] at yes_ok
  have low:=t.shots_times_rate (VerifierMaskPhysicalWindow.physical_rate (pad x))
    (by rwa [eq]) (by rwa [eq])
  have pos : 0≤2*(3/16:ℝ)^x.length := by positivity
  have cap : born (pad x)≤2*(3/16:ℝ)^x.length :=
    ((VerifierMaskHornRepeat.repeated_born x).2).trans (by
      simpa using mul_le_mul_of_nonneg_left (VerifierMaskPhysicalWindow.physical_rate x).2 pos)
  have h:=low.trans (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg q))
  have bound := mul_le_mul_of_nonneg_right h (by positivity : 0≤(16/3:ℝ)^x.length)
  have simplify : ((q:ℝ)*(2*(3/16:ℝ)^x.length))*(16/3:ℝ)^x.length=2*q := by
    rw [show ((q:ℝ)*(2*(3/16:ℝ)^x.length))*(16/3:ℝ)^x.length=
      (2*q)*((3/16:ℝ)^x.length*(16/3:ℝ)^x.length) by ring,←mul_pow]
    norm_num
  rw [simplify] at bound
  linarith

end PhysicalPnp.VerifierMaskCollectiveReadout
