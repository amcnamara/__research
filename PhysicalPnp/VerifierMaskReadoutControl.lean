import PhysicalPnp.VerifierMaskCollectiveReadout

/-! Full-file control on the very pair used in the joint flag-copy bound.
One native head reads the fourth public bit. This distinguishes positive
native images from the all-ones quiet file of the same length. Both yes
and no sources with a nonempty padding header have this bit set to zero. -/
namespace PhysicalPnp.VerifierMaskReadoutControl

open VerifierMaskFlagMeasurement (Transcript probability)
open VerifierMaskFlagDensity (matrix)
open VerifierMaskCollectiveReadout (quiet)
open VerifierMaskHornRepeat (pad)
open FixedSearchFingerprint (Effect)

def reader : Machine where
  extraStates := 3
  workSymbols := 0
  transition i s := match i.val with
    | 0 => ⟨.right,.live 1,s⟩
    | 1 => ⟨.right,.live 2,s⟩
    | 2 => ⟨.right,.live 3,s⟩
    | _ => ⟨.stay,.halt (decide (s=Sum.inl (.bit false))),s⟩

def reads (y : Word) := decide (layout y [] 3=.bit false)

theorem four (y : Word) : (reader.run (reader.initial y []) 4).control=.halt (reads y) := by
  change Control.halt (decide (Sum.inl (layout y [] 3)=(Sum.inl (.bit false) : Symbol 0)))=_
  simp [reads]

theorem inP : InP reads := ⟨reader,4,fun y=>by simpa using four y⟩

theorem quiet_bit (n : ℕ) : reads (quiet n)=false := by
  rcases n with _|_|_|_|n <;> rfl

theorem header_bit (bit : Bool) (tail : Word) : reads (pad (bit::tail))=true := rfl

theorem yes_bit (x : Word) (yes : HistoryCNF.binarySATLanguage x=true) : reads (pad x)=true := by
  cases x with
  | nil =>
    have contradiction : HistoryCNF.binarySATLanguage []=false := rfl
    rw [contradiction] at yes
    contradiction
  | cons b s => exact header_bit b s

/-- The two ordinary control runs are on the same raw words whose retained
flags enter the measurement bound. -/
theorem same_files (x : Word) (yes : HistoryCNF.binarySATLanguage x=true) (E : Effect (Transcript q))
    (quiet_ok : probability E (matrix (quiet (pad x).length))≤1/3)
    (yes_ok : 2/3≤probability E (matrix (pad x))) :
    ((reader.run (reader.initial (pad x) []) 4).control=.halt true) ∧
      ((reader.run (reader.initial (quiet (pad x).length) []) 4).control=.halt false) ∧
      (16/3:ℝ)^x.length≤4*q :=
  ⟨(four _).trans (congrArg Control.halt (yes_bit x yes)),
   (four _).trans (congrArg Control.halt (quiet_bit _)),
   VerifierMaskCollectiveReadout.native_lower x E quiet_ok yes_ok⟩

/-- Another no input with a nonempty header is accepted by this same short
rule. This prevents promoting the matched-pair control to a SAT decider. -/
theorem misses_no : reads (pad [true])=true ∧ HistoryCNF.binarySATLanguage (pad [true])=false :=
  ⟨header_bit true [],(VerifierMaskHornRepeat.answer _).trans rfl⟩

end PhysicalPnp.VerifierMaskReadoutControl
