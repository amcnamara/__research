import PhysicalPnp.VerifierMaskHornRecoveryMealy
import PhysicalPnp.VerifierMaskRigidityRaw
import PhysicalPnp.FixedSearchLast

/-! Turn a finite transducer on literal polarities into a transducer on raw
CNF bytes. The latter writes zero at all structural and numeral positions.
A trace on literal truth values consequently writes a genuine full mask. -/
namespace PhysicalPnp.VerifierMaskHornRecovery.SignStream

open Std.Sat
open Mealy
open VerifierMaskSlots (Phase next)
open BinarySATGrammar (Tape Marked MarkedFormula formTape clauseTape litTape digitTape frameTape)
open private erase input_formula from PhysicalPnp.BinarySATGrammar
open private spelled spelling written numeral from PhysicalPnp.FixedSearchLast
open private notes from PhysicalPnp.VerifierMaskRigidityMarks

inductive Trace (C : Code Q) : Q→Tape→Q→Prop
  | nil (q) : Trace C q [] q
  | cons {q t r b f} (value : C.emit q b=f) (tail : Trace C (C.step q b) t r) :
    Trace C q ((b,f)::t) r

theorem Trace.word {C : Code Q} {q r t} (h : Trace C q t r) :
    transform C q (t.map Prod.fst)=t.map Prod.snd := by
  induction h with
  | nil=>rfl
  | cons eq _ ih=>simp only [List.map_cons,transform,eq,ih]

theorem Trace.append {C : Code Q} {q r s t u} (a : Trace C q t r) (b : Trace C r u s) :
    Trace C q (t++u) s := by
  induction a with
  | nil=>exact b
  | cons v _ ih=>exact .cons v (ih b)

theorem Trace.cut {C : Code Q} {q r : Q} (t u : Tape) (run : Trace C q (t++u) r) :
    ∃s,Trace C q t s ∧ Trace C s u r := by
  induction t generalizing q with
  | nil=>exact ⟨q,.nil _,run⟩
  | cons a t ih=>
    cases run with
    | cons v tail=>
      obtain ⟨s,l,end_⟩:=ih tail
      exact ⟨s,.cons v l,end_⟩

def lift (C : Code Q) : Code (Phase×Q) where
  first:=(.top,C.first)
  step q b:=(next q.1 b,if q.1=.sign then C.step q.2 b else q.2)
  emit q b:=if q.1=.sign then C.emit q.2 b else false

private theorem digits (C : Code Q) (q : Q) (ds : Word) :
    Trace (lift C) (.tag,q) (digitTape ds) (.clause,q) := by
  induction ds with
  | nil=>exact .cons rfl (.nil _)
  | cons b ds ih=>exact .cons rfl (.cons rfl ih)

def signs (c : List Marked) : Tape := c.map (fun l=>(l.1.2,l.2))

private theorem row (C : Code Q) (q r : Q) (c : List Marked) (h : Trace C q (signs c) r) :
    Trace (lift C) (.clause,q) (clauseTape c) (.top,r) := by
  induction c generalizing q with
  | nil=>cases h; exact .cons rfl (.nil _)
  | cons l c ih=>
    cases h with
    | cons ok tail=>
      have one : Trace (lift C) (.sign,q) (litTape l) (.clause,C.step q l.1.2) :=
        .cons ok (digits C _ _)
      exact .cons rfl (one.append (ih _ tail))

theorem framed (C : Code Q) (q r : Q) (F : MarkedFormula) (h : Trace C q (F.flatMap signs) r) :
    Trace (lift C) (.top,q) (formTape F) (.stop,r) := by
  induction F generalizing q with
  | nil=>cases h; exact .cons rfl (.nil _)
  | cons c F ih=>
    obtain ⟨s,left,right⟩:=Trace.cut (signs c) _ h
    exact .cons rfl ((row C _ _ _ left).append (ih _ right))

def onNat (v : Fin n→Bool) (i : ℕ) := if h : i<n then v ⟨i,h⟩ else false
private def annotated (F : CNF (Fin n)) (v : Fin n→Bool) : MarkedFormula :=
  F.map (List.map (fun l=>((l.1.val.bits,l.2),v l.1 == l.2)))

private theorem raw_input (F : CNF (Fin n)) (v : Fin n→Bool) :
    (formTape (annotated F v)).map Prod.fst=HistoryCNF.serialize F := by
  rw [input_formula,←written]
  simp [annotated,erase,spelled,spelling,List.map_map,Function.comp_def]
  rfl

private theorem flags (F : CNF (Fin n)) (v : Fin n→Bool) :
    VerifierMaskRigidity.marked (spelled F) (VerifierMaskRigidity.full (spelled F) (onNat v))=annotated F v := by
  apply List.ext_getElem
  · simp [VerifierMaskRigidity.marked,spelled,annotated]
  · intro j hj hj'; apply List.ext_getElem
    · simp [VerifierMaskRigidity.marked,notes,spelled,spelling,annotated]
    · intro k hk hk'
      simp [VerifierMaskRigidity.marked,notes,spelled,spelling,annotated,VerifierMaskRigidity.full,
        VerifierMaskRigidity.truth,BinarySATRaw.value,numeral,onNat,List.get_eq_getElem]

def truthTrace (F : CNF (Fin n)) (v : Fin n→Bool) : Tape :=
  F.flatMap (List.map (fun l=>(l.2,v l.1 == l.2)))

theorem full_output (C : Code Q) (F : CNF (Fin n)) (v : Fin n→Bool) (r : Q)
    (truth : Trace C C.first (truthTrace F v) r) :
    output (lift C) (HistoryCNF.serialize F)=VerifierMaskRigidity.fullMask (HistoryCNF.serialize F) (onNat v) := by
  have trace : Trace C C.first ((annotated F v).flatMap signs) r := by
    simpa [annotated,signs,truthTrace,List.flatMap_map,List.map_map,Function.comp_def] using truth
  have bytes := (framed C C.first r (annotated F v) trace).word
  rw [raw_input] at bytes
  rw [←written,VerifierMaskRigidity.fullMask_code,VerifierMaskRigidity.mask,flags,written]
  exact bytes

end PhysicalPnp.VerifierMaskHornRecovery.SignStream
