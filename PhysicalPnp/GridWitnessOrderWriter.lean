import PhysicalPnp.GridWitnessOrderFiles
import PhysicalPnp.VerifierMaskSlotWriter
import PhysicalPnp.FixedSearchLast

/-! A single fixed ordinary tape machine writes a valid occurrence mask for
every grid. Its scan treats every literal sign as selected. All grid literals
are negative, so this is exactly the mask of the zero assignment. -/
namespace PhysicalPnp.GridWitnessOrder
open BinarySATRaw (digitsCode clauseCode code)
open BinarySATGrammar (digitTape clauseTape formTape frameTape litTape)
open VerifierMaskSlots (slots next)
open VerifierMaskRigidity (mask marked full)
open private frame from PhysicalPnp.HistoryCNF
open private notes from PhysicalPnp.VerifierMaskRigidityMarks
open private spelling spelled written from PhysicalPnp.FixedSearchLast

private theorem digit_slots (ds tail : Word) : slots .tag (digitsCode ds++tail)=
    (digitTape ds).map Prod.snd ++ slots .clause tail := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
    change false :: false :: slots .tag (digitsCode ds++tail)=
      false :: false :: ((digitTape ds).map Prod.snd++slots .clause tail)
    rw [ih]

private def marks (c : List BinarySATRaw.Literal) : List BinarySATGrammar.Marked := c.map (fun l=>(l,true))

private theorem row_slots (c : List BinarySATRaw.Literal) (tail : Word) :
    slots .clause (clauseCode c++tail)=(clauseTape (marks c)).map Prod.snd++slots .top tail := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    change slots .clause ((true::((l.2::digitsCode l.1)++clauseCode c))++tail)=
      (( (true,false)::(( (l.2,true)::digitTape l.1)++clauseTape (marks c))).map Prod.snd)++_
    simp only [List.cons_append,List.map_cons,List.map_append,List.append_assoc,slots,next,
      Bool.false_eq_true,if_true,reduceCtorEq,decide_false,decide_true]
    rw [digit_slots,ih]

private theorem file_slots (R : BinarySATRaw.Formula) (tail : Word) :
    slots .top (code R++tail)=(formTape (R.map marks)).map Prod.snd++slots .stop tail := by
  induction R with
  | nil => rfl
  | cons c R ih =>
    change slots .top ((true::(clauseCode c++code R))++tail)=
      (((true,false)::(clauseTape (marks c)++formTape (R.map marks))).map Prod.snd)++_
    simp only [List.cons_append,List.map_cons,List.map_append,List.append_assoc,slots,next,
      if_true,reduceCtorEq,decide_false]
    rw [row_slots,ih]

theorem all_slots (R : BinarySATRaw.Formula) :
    slots .top (code R)=mask R (fun _ _=>true) := by
  have marked_ : marked R (fun _ _=>true)=R.map marks := by
    apply List.ext_getElem
    · simp [marked]
    · intro j h1 h2
      apply List.ext_getElem <;> simp [marked,notes,marks]
  unfold mask
  rw [marked_]
  simpa [slots] using file_slots R []

theorem written_mask (k : ℕ) : slots .top (file k)=nativeMask (k:=k) (fun _=>false) := by
  let R := spelled (formula k)
  have neg : ∀ c∈R, ∀ l∈c, l.2=false := by
    intro c hc l hl
    obtain ⟨cl,hcl,rfl⟩ := List.mem_map.mp hc
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hcl
    simp [spelling,row] at hl
    obtain rfl|rfl := hl <;> rfl
  have flags : full R (valuation (k:=k) (fun _=>false))=fun _ _=>true := by
    funext j i
    have sign := neg (R.get j) (List.get_mem R j) _ (List.get_mem (R.get j) i)
    simpa [full,VerifierMaskRigidity.truth,BinarySATRaw.value,valuation] using sign
  change slots .top (HistoryCNF.serialize (formula k))=VerifierMaskRigidity.fullMask
    (HistoryCNF.serialize (formula k)) _
  rw [←written,VerifierMaskRigidity.fullMask_code,all_slots,flags]

open private table from PhysicalPnp.VerifierMaskSlotWriter
open private readSymbol from PhysicalPnp.ConeLoaderTable

/-- The same transition table works at all sizes directly from the raw bits,
without being given the grid dimensions, assignment or the variables' order. -/
theorem native_writer : ∃ (M : Machine) (out : Symbol M.workSymbols→Mark),∀k,
    let w:=file k
    let c:=M.run (M.initial w []) (2*w.length+3)
    c.control=.halt true ∧ MachineReduction.Fresh M out (nativeMask (k:=k) (fun _=>false)) c ∧
      BinarySATVerifier.accepts w (nativeMask (k:=k) (fun _=>false))=true := by
  let A:=Fintype.equivFin (Bool×Mark)
  let Q:=Fintype.equivFin VerifierMaskSlots.Writer.Mode
  refine ⟨table.machine Q A,Prod.snd ∘ readSymbol table A,fun k=>?_⟩
  obtain ⟨stopped,wrote⟩ := VerifierMaskSlots.Writer.native (file k)
  exact ⟨stopped,written_mask k ▸ wrote,native_witness k⟩

end PhysicalPnp.GridWitnessOrder
