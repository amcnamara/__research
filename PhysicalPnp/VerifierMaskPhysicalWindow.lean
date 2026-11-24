import PhysicalPnp.VerifierMaskHornRepeatMass
import PhysicalPnp.VerifierMaskSlotHardware
import PhysicalPnp.Precision

/-! A promise expressed only in the original file length, the number of
accepted preparations and the observable Born probability. An ordinary
polynomial transducer maps every SAT decision into this promise. Independent
acceptance-flag detectors on the same words satisfy an exponential lower
bound even with arbitrary randomized postprocessing of the transcript. -/
namespace PhysicalPnp.VerifierMaskPhysicalWindow

open VerifierProjectionLine (Fiber)
open VerifierMaskSlotSuperposition (born born_count h positive_iff)
open VerifierMaskHornRepeat (pad born_pad pad_length)
open Precision (ShotTest)

/-- One exponent per fifteen raw bits. Both constraints are statistics of
this file, with no reference to the encoding used in the reduction. -/
def Window (y : Word) :=
  (Nat.card (Fiber y true)=0 ∨ 3^(y.length/15)≤Nat.card (Fiber y true)) ∧
    born y≤(3/8:ℝ)^(y.length/15)

theorem physical_rate (x : Word) : born x∈Set.Icc (0:ℝ) 1 := by
  rw [born_count]
  refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
  have parts:=VerifierMaskHybrid.rejected_card x
  exact_mod_cast (show Nat.card (Fiber x true)≤2^h x by omega)

private theorem empty_of_no (x : Word) (no : HistoryCNF.binarySATLanguage x=false) : Nat.card (Fiber x true)=0 := by
  by_contra nonempty
  have pos : 0<born x := by
    rw [born_count]
    exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero nonempty)) (by positivity)
  have yes:=(positive_iff x).mp pos
  simp [no] at yes

theorem pad_window (x : Word) : Window (pad x) := by
  have reduced : (pad x).length/15=x.length := by rw [pad_length,Nat.mul_div_cancel_left _ (by decide)]
  unfold Window
  rw [reduced]
  constructor
  · cases yes : HistoryCNF.binarySATLanguage x with
    | false => exact Or.inl (empty_of_no _ ((VerifierMaskHornRepeat.answer x).trans yes))
    | true => exact Or.inr (VerifierMaskHornRepeat.many x yes)
  · have nonneg : 0≤(3/8:ℝ)^x.length := by positivity
    exact (born_pad x).trans (by simpa using mul_le_mul_of_nonneg_left (physical_rate x).2 nonneg)

/-- A reader may give arbitrary answers off the promise. Its clock and
binary input convention are those of ordinary deterministic P. -/
theorem reader_iff : (∃ D : Language, InP D ∧ ∀y,Window y → D y=HistoryCNF.binarySATLanguage y) ↔ PEqualsNP := by
  constructor
  · rintro ⟨D,clock,correct⟩
    exact VerifierMaskHornRepeat.image_iff.mp ⟨D,clock,fun x=>correct _ (pad_window x)⟩
  · intro eq
    exact ⟨_,HistoryWriter.Reduction.raw_sat_iff.mpr eq,fun _ _=>rfl⟩

/-- A detector supplied only with independent copies of the acceptance
flag must separate the indicated rate from zero at two-sided error 1/3. -/
theorem shots (y : Word) (win : Window y) {q : ℕ} (test : ShotTest q)
    (quiet : test.accept 0≤1/3) (lit : 2/3≤test.accept (born y)) :
    (8/3:ℝ)^(y.length/15)≤2*q := by
  have lo:=test.shots_times_rate (physical_rate y) quiet lit
  have cap:=lo.trans (mul_le_mul_of_nonneg_left win.2 (Nat.cast_nonneg q))
  have full:=mul_le_mul_of_nonneg_right cap (by positivity : 0≤(8/3:ℝ)^(y.length/15))
  rw [mul_assoc,←mul_pow,show (3/8:ℝ)*(8/3)=1 by norm_num,one_pow,mul_one] at full
  linarith

theorem native_shots (x : Word) {q : ℕ} (test : ShotTest q) (quiet : test.accept 0≤1/3)
    (lit : 2/3≤test.accept (born (pad x))) : (8/3:ℝ)^x.length≤2*q := by
  simpa [pad_length,Nat.mul_div_cancel_left] using shots (pad x) (pad_window x) test quiet lit

end PhysicalPnp.VerifierMaskPhysicalWindow
