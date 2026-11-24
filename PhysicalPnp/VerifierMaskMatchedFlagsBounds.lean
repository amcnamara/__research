import PhysicalPnp.VerifierMaskMatchedFlags
import PhysicalPnp.VerifierMaskMatchedFlagsNative
import PhysicalPnp.VerifierMaskFlagOptimum
import PhysicalPnp.LastSymbolMachine
import PhysicalPnp.ProjectionPaddingHorizon

/-! Two well-formed inputs with identical sign-slot preparations. Each
resource comparison refers to this same positive/negative pair. -/
namespace PhysicalPnp.VerifierMaskMatchedFlags

open VerifierMaskSlotSuperposition (born)
open VerifierMaskFlagDensity (matrix matrix_eq)
open VerifierMaskFlagMeasurement (Transcript qubit probability)
open FixedSearchFingerprint (Effect)

/-- Exact two-sided, one-third-error feasibility of any collective
measurement on the actual retained flags of the two valid files. -/
theorem quantum_iff (n q : ℕ) :
    (∃E : Effect (Transcript q),probability E (matrix (file n false))≤1/3 ∧
      2/3≤probability E (matrix (file n true))) ↔ (1-(3/16:ℝ)^(11+4*n)/4)^q≤1/2 := by
  rw [matrix_eq,matrix_eq,born_false,born_true]
  apply VerifierMaskFlagMeasurement.feasible_iff
  rw [←born_true]
  exact VerifierMaskPhysicalWindow.physical_rate _

theorem quantum_lower (n : ℕ) (E : Effect (Transcript q))
    (quiet_ok : probability E (matrix (file n false))≤1/3)
    (yes_ok : 2/3≤probability E (matrix (file n true))) : 2*(16/3:ℝ)^(11+4*n)≤q := by
  obtain ⟨t,same⟩:=VerifierMaskFlagMeasurement.classical_equivalent E
  rw [matrix_eq,born_false] at quiet_ok
  rw [matrix_eq] at yes_ok
  have need:=t.shots_times_rate (VerifierMaskPhysicalWindow.physical_rate (file n true))
    (by rwa [same]) (by rwa [same])
  rw [born_true] at need
  have scaled:=mul_le_mul_of_nonneg_right need (by positivity : 0≤(16/3:ℝ)^(11+4*n))
  have eq : (q:ℝ)*((3/16:ℝ)^(11+4*n)/4)*(16/3:ℝ)^(11+4*n)=(q:ℝ)/4 := by
    rw [show (q:ℝ)*((3/16:ℝ)^(11+4*n)/4)*(16/3:ℝ)^(11+4*n)=
      ((q:ℝ)/4)*((3/16:ℝ)^(11+4*n)*(16/3:ℝ)^(11+4*n)) by ring,←mul_pow]
    norm_num
  rw [eq] at scaled
  linarith

private theorem head_before (M : Machine) (front left right : Word) (s t : ℕ)
    (no : (M.run (M.initial (front++left) []) s).control=.halt false)
    (yes : (M.run (M.initial (front++right) []) t).control=.halt true) : front.length<min s t := by
  apply lt_min
  · by_contra! soon
    have eq := LastSymbolControl.prefix_control M front left right s soon
    exact Bool.false_ne_true (M.halt_unique _ (eq.symm.trans no) yes)
  · by_contra! soon
    have eq := LastSymbolControl.prefix_control M front left right t soon
    exact Bool.false_ne_true (M.halt_unique _ no (eq.trans yes))

/-- A correct head must actually reach the differing bit on both files.
The two stopping clocks may be unrelated and input-dependent. -/
theorem head_lower (n : ℕ) (M : Machine) (s t : ℕ)
    (no : (M.run (M.initial (file n false) []) s).control=.halt false)
    (yes : (M.run (M.initial (file n true) []) t).control=.halt true) :
    14*(11+4*n)+(7+2*n)<min s t := by
  rw [file_split] at no yes
  simpa [fileBefore_length] using head_before M (fileBefore n) (false::after n) (true::after n) s t no yes

/-- A radius-one physical computation observed at the origin needs the
signal from the same public site even if it updates its entire line. -/
theorem origin_lower (n : ℕ) (D : LocalDevice) (t : ℕ)
    (differs : D.output (file n false) t≠D.output (file n true) t) :
    14*(11+4*n)+(7+2*n)≤t := by
  by_contra! early
  have short : t<(fileBefore n).length := by simpa [fileBefore_length] using early
  rw [file_split,file_split] at differs
  exact differs (ProjectionPadding.Horizon.common_prefix D _ _ _ _ short)

/-- One native scanner reaches both verdicts within one pass on these
same bytes. Every joint flag-only procedure with the stated errors pays
the copy lower bound on exactly this valid pair. -/
theorem same_pair (n : ℕ) (E : Effect (Transcript q))
    (quiet_ok : probability E (matrix (file n false))≤1/3)
    (yes_ok : 2/3≤probability E (matrix (file n true))) :
    (∀b : Bool,(VerifierMaskMatchedFlagsNative.machine.run
      (VerifierMaskMatchedFlagsNative.machine.initial (file n b) []) (15*(11+4*n)+1)).control=.halt b) ∧
    2*(16/3:ℝ)^(11+4*n)≤q := by
  refine ⟨fun b=>?_,quantum_lower n E quiet_ok yes_ok⟩
  rw [←file_length n b]
  exact VerifierMaskMatchedFlagsNative.native n b

end PhysicalPnp.VerifierMaskMatchedFlags
