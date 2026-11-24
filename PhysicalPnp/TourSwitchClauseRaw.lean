import PhysicalPnp.TourSwitchClauseTables
import PhysicalPnp.HistoryWriterReduction
import PhysicalPnp.VerifierMaskRigidityRaw
import PhysicalPnp.Transmission

/-! The public word is the project's original binary SAT file. Its parser
determines all the public permutations. Only one Boolean per distinct name
is private. An accepted orbit setting writes an actual native SAT mask. -/
namespace PhysicalPnp.TourSwitchClauseRouter

open Std.Sat
open SpectralRawFormula (Packed)

def search (p : Packed) : Option (Fin p.names.length→Bool) :=
  let B:=build (slots p.formula) p.formula
  (Transmission.assignments p.names.length).find? (inspect B)

theorem search_sound (p : Packed) (a : Fin p.names.length→Bool) (found : search p=some a) :
    p.formula.eval a=true := (inspect_iff _ _).1 (List.find?_some found)

theorem search_iff (p : Packed) :
    (search p).isSome=true ↔ ∃ a,p.formula.eval a=true := by
  constructor
  · intro ok
    obtain ⟨a,found⟩:=Option.isSome_iff_exists.mp ok
    exact ⟨a,search_sound p a found⟩
  · rintro ⟨a,ok⟩
    cases found : search p with
    | some r=>rfl
    | none=>exact False.elim (List.find?_eq_none.mp found a (Transmission.mem_assignments _) ((inspect_iff _ _).2 ok))

def language (w : Word) : Bool :=
  (SpectralRawFormula.parse w).any fun p=>(search p).isSome

theorem raw_eq (w : Word) : language w=HistoryCNF.binarySATLanguage w := by
  apply Bool.eq_iff_iff.mpr
  rw [language,HistoryCNF.binarySATLanguage_correct,SpectralRawFormula.parse_sat]
  cases h:SpectralRawFormula.parse w <;> simp [search_iff]

theorem inP_iff : InP language ↔ PEqualsNP := by
  rw [show language=HistoryCNF.binarySATLanguage from funext raw_eq]
  exact HistoryWriter.Reduction.raw_sat_iff

theorem inNP : InNP language := by
  rw [show language=HistoryCNF.binarySATLanguage from funext raw_eq]
  exact BinarySATMembership.inNP

def nativeMask (w : Word) (p : Packed) (a : Fin p.names.length→Bool) :=
  VerifierMaskRigidity.fullMask w (SpectralRawFormula.extend p a)

theorem checked_mask (w : Word) (p : Packed) (parsed : SpectralRawFormula.parse w=some p)
    (a : Fin p.names.length→Bool) (orbit : inspect (build (slots p.formula) p.formula) a=true) :
    BinarySATVerifier.accepts w (nativeMask w p a)=true := by
  obtain ⟨F,raw,rfl⟩ := (SpectralRawFormula.parse_eq ..).1 parsed
  apply VerifierMaskRigidity.fullMask_accepts w F raw
  apply (HotReadout.violations_zero ..).1
  rw [SpectralRawFormula.extend_energy]
  exact (HotReadout.violations_zero ..).2 ((inspect_iff _ _).1 orbit)

def recover (w : Word) : Option Word := do
  let p←SpectralRawFormula.parse w
  let a←search p
  return nativeMask w p a

theorem recover_iff (w : Word) : (recover w).isSome=HistoryCNF.binarySATLanguage w := by
  rw [←raw_eq,language]
  cases parsed : SpectralRawFormula.parse w with
  | none => simp [recover,parsed]
  | some p => cases found : search p <;> simp [recover,parsed,found]

theorem verified (w out : Word) (found : recover w=some out) : BinarySATVerifier.accepts w out=true := by
  obtain ⟨p,h,next⟩ := Option.bind_eq_some.mp found
  obtain ⟨a,hit,last⟩ := Option.bind_eq_some.mp next
  have same : nativeMask w p a=out := Option.some.inj last
  rw [←same]
  exact checked_mask w p h a (List.find?_some hit)

theorem raw_sizes (w : Word) (p : Packed) (parsed : SpectralRawFormula.parse w=some p) :
    let d:=states (slots p.formula) p.formula.length
    p.names.length≤w.length ∧ d≤2*(w.length+1)^2 ∧ cells p.names.length d≤4*(w.length+1)^3 := by
  obtain ⟨names,shape⟩:=SpectralRawFormula.parse_budget w p parsed
  have vars:p.names.length≤w.length:=by omega
  have cls:p.formula.length+1≤w.length+1:=by omega
  have lits:width p.formula≤w.length:=(width_le _).trans (by omega)
  have phases:slots p.formula+1≤2*(w.length+1):=by
    rw [slot_count]; exact (modulus_spec _).2.2.trans (by omega)
  have d : states (slots p.formula) p.formula.length≤2*(w.length+1)^2 := by
    simpa [states,pow_two,mul_assoc] using Nat.mul_le_mul phases cls
  refine ⟨vars,d,?_⟩
  have count : 2*p.names.length+1≤2*(w.length+1) := by omega
  exact (Nat.mul_le_mul count d).trans_eq (by ring)

end PhysicalPnp.TourSwitchClauseRouter
