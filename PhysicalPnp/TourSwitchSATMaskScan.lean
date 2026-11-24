import PhysicalPnp.VerifierMaskHornEmit

/-! A tail-recursive sign-site emitter for the longer tour SAT files.
The implementation accumulates bits in reverse order and charges the final
linear reversal separately from the previously verified phase scanner. -/
namespace PhysicalPnp.TourSwitchSAT

open VerifierMaskSlots (Phase next)
open ClauseEnergyPolynomial (Meter)
open SpectralRawFormula (Packed)

private def accumulate (q : Phase) (flags : Word) : Word → Word → ℕ → Meter Word
  | [],acc,t => ⟨acc.reverse,t+1⟩
  | b::bs,acc,t => if q=.sign then
      accumulate (next q b) flags.tail bs (flags.headD false::acc) (t+5)
    else
      accumulate (next q b) flags bs (false::acc) (t+3)

private theorem accumulated (q : Phase) (flags xs acc : Word) (t : ℕ) :
    (accumulate q flags xs acc t).value=acc.reverse++(VerifierMaskHornEmit.scan q flags xs).value ∧
    (accumulate q flags xs acc t).work=t+(VerifierMaskHornEmit.scan q flags xs).work := by
  induction xs generalizing q flags acc t with
  | nil => simp [accumulate,VerifierMaskHornEmit.scan]
  | cons b bs ih =>
    by_cases sign : q=.sign
    · have h := ih (next q b) flags.tail (flags.headD false::acc) (t+5)
      simp only [accumulate,VerifierMaskHornEmit.scan,sign,if_true,true_and] at *
      exact ⟨by simpa using h.1,by omega⟩
    · have h := ih (next q b) flags (false::acc) (t+3)
      simp only [accumulate,VerifierMaskHornEmit.scan,sign,if_false] at *
      exact ⟨by simpa using h.1,by omega⟩

def emitMask (x : Word) (p : Packed) (v : Vector Bool p.names.length) : Meter Word :=
  let flags := VerifierMaskHornEmit.collect v p.formula
  let output := accumulate .top flags.value x [] 0
  ⟨output.value,output.work+flags.work+2*x.length+2⟩

theorem emitMask_value (x : Word) (p : Packed) (v : Vector Bool p.names.length) :
    (emitMask x p v).value=(VerifierMaskHornEmit.emit x p v).value := by
  simpa [emitMask,VerifierMaskHornEmit.emit] using
    (accumulated .top (VerifierMaskHornEmit.collect v p.formula).value x [] 0).1

theorem emitMask_work (x : Word) (p : Packed) (v : Vector Bool p.names.length) :
    (emitMask x p v).work=(VerifierMaskHornEmit.emit x p v).work+2*x.length+1 := by
  simp only [emitMask,VerifierMaskHornEmit.emit,(accumulated ..).2,Nat.zero_add]
  omega

/-- Copy the public verifier's selected literals in a left-to-right pass. -/
private def selectedRev : Word → Word → List BinarySATVerifier.Lit → List BinarySATVerifier.Lit
  | a::xs, f::fs, acc =>
    selectedRev xs fs (if f then (BinarySATGrammar.address xs,a)::acc else acc)
  | _, _, acc => acc.reverse

private theorem selectedRev_spec (x flags : Word) (acc : List BinarySATVerifier.Lit) :
    selectedRev x flags acc=acc.reverse++BinarySATGrammar.selected x flags := by
  induction x generalizing flags acc with
  | nil => cases flags <;> simp [selectedRev,BinarySATGrammar.selected]
  | cons a xs ih =>
    cases flags with
    | nil => simp [selectedRev,BinarySATGrammar.selected]
    | cons f fs => cases f <;> simp [selectedRev,BinarySATGrammar.selected,ih]

/-- The public SAT acceptance test with stack-safe collection of marked signs. -/
def acceptsMask (x flags : Word) : Bool :=
  BinarySATVerifier.pass .top x flags &&
    let chosen := selectedRev x flags []
    BinarySATVerifier.agree chosen chosen

theorem acceptsMask_eq (x flags : Word) : acceptsMask x flags=BinarySATVerifier.accepts x flags := by
  simp [acceptsMask,BinarySATVerifier.accepts,selectedRev_spec]

end PhysicalPnp.TourSwitchSAT
