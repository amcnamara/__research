import PhysicalPnp.VerifierMaskParityRepair
import PhysicalPnp.VerifierMaskSingletonReader

/-! The parity candidate is tested on the original spelling. Any satisfiable
odd-row system yields an actual accepting private tape, including the case
of a unique compatible physical preparation. -/
namespace PhysicalPnp.VerifierMaskParityRepair

open Std.Sat

def recover (x : Word) : Option Word := do
  let F ← HistoryCNF.parse x
  let a ← oddModel F
  return VerifierMaskRigidity.fullMask x a

theorem recover_sound (x w : Word) (hit : recover x=some w) : BinarySATVerifier.accepts x w=true := by
  cases parsed : HistoryCNF.parse x with
  | none=>simp [recover,parsed] at hit
  | some F=>
    cases got : oddModel F with
    | none=>simp [recover,parsed,got] at hit
    | some a=>
      obtain rfl : VerifierMaskRigidity.fullMask x a=w := by simpa [recover,parsed,got] using hit
      exact VerifierMaskRigidity.fullMask_accepts x F parsed a (oddModel_sound F a got)

theorem recover_iff (x : Word) :
    (recover x).isSome=true ↔ ∃F,HistoryCNF.parse x=some F ∧ ∃a,OddRows F a := by
  cases parsed : HistoryCNF.parse x with
  | none=>simp [recover,parsed]
  | some F=>
    simp only [parsed,Option.some.injEq,exists_eq_left']
    rw [←oddModel_iff]
    cases got : oddModel F <;> simp [recover,parsed,got]

theorem singleton (x : Word) (single : Nat.card (VerifierProjectionLine.Fiber x true)=1) :
    ∃w,recover x=some w ∧ BinarySATVerifier.accepts x w=true := by
  obtain ⟨F,parsed,a,yes⟩:=VerifierMaskSingletonReader.parsed_of_positive x (by omega)
  have rigid := (VerifierMaskRigidity.singleton x F parsed single).2.1 a yes
  have good : OddRows F a := fun c hc=>by rw [rigid c hc]; decide
  obtain ⟨w,ok⟩:=Option.isSome_iff_exists.mp ((recover_iff x).mpr ⟨F,parsed,a,good⟩)
  exact ⟨w,ok,recover_sound x w ok⟩

/-- A satisfiable single row can fail the odd-row test because it repeats
one literal twice. The zero row in its parity matrix has target true. -/
theorem repeated_literal :
    let F : CNF ℕ := [[(0,true),(0,true)]]
    F.eval (fun _=>true)=true ∧ (oddModel F).isSome=false := by
  refine ⟨rfl,Bool.eq_false_iff.mpr ?_⟩
  rintro hit
  obtain ⟨a,h⟩:=(oddModel_iff _).mp hit
  have no:=h _ List.mem_cons_self
  have rem:=Nat.odd_iff.mp no
  cases e : a 0 <;> simp [List.countP_cons,e] at rem

end PhysicalPnp.VerifierMaskParityRepair
