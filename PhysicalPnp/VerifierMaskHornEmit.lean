import PhysicalPnp.VerifierMaskHornRecoverySignStream
import PhysicalPnp.ClauseEnergyPolynomialCost

/-! Indexed emission of a full verifier mask from an already packed model.
Traverse the packed literals once to collect their truth bits. A second scan
follows the original byte framing and writes these bits only at sign sites.
Numeric decoding, repacking and searches by variable name are unnecessary. -/
namespace PhysicalPnp.VerifierMaskHornEmit

open Std.Sat SpectralRawFormula
open ClauseEnergyPolynomial (Meter)
open VerifierMaskSlots (Phase next)
open VerifierMaskHornRecovery
open VerifierMaskHornRecovery.SignStream (Trace signs lift framed)
open BinarySATGrammar (MarkedFormula formTape)
open VerifierMaskRigidity (truth full marked)
open private notes erased from PhysicalPnp.VerifierMaskRigidityMarks
open private input_formula from PhysicalPnp.BinarySATGrammar

def truths (F : CNF α) (a : α→Bool) : Word :=
  F.flatMap (List.map (fun l=>a l.1 == l.2))

/-- Prepending the row to its final tail avoids copying the previously
emitted rows. Charge a row-end case, then a literal visit, indexed model
read, sign comparison and output cons per literal. -/
def collectRow (v : Vector Bool n) : CNF.Clause (Fin n) → Word → Meter Word
  | [],tail => ⟨tail,1⟩
  | l::cs,tail =>
    let rest := collectRow v cs tail
    ⟨(v.get l.1 == l.2)::rest.value,4+rest.work⟩

def collect (v : Vector Bool n) : CNF (Fin n) → Meter Word
  | [] => ⟨[],1⟩
  | c::cs =>
    let rest := collect v cs
    let row := collectRow v c rest.value
    ⟨row.value,1+rest.work+row.work⟩

theorem row_spec (v : Vector Bool n) (c : CNF.Clause (Fin n)) (tail : Word) :
    (collectRow v c tail).value=c.map (fun l=>v.get l.1 == l.2)++tail ∧
    (collectRow v c tail).work=4*c.length+1 := by
  induction c with
  | nil => exact ⟨rfl,rfl⟩
  | cons l cs ih => simp [collectRow,ih.1,ih.2]; omega

theorem collect_spec (v : Vector Bool n) (F : CNF (Fin n)) :
    (collect v F).value=truths F v.get ∧ (collect v F).work≤4*LocalCNF.records F+1 := by
  induction F with
  | nil => exact ⟨rfl,by rfl⟩
  | cons c cs ih =>
    have row:=row_spec v c (collect v cs).value
    constructor
    · change (collectRow v c (collect v cs).value).value = _
      rw [row.1,ih.1]
      rfl
    · change 1+(collect v cs).work+_≤4*((1+c.length)+LocalCNF.records cs)+1
      rw [row.2]
      omega

/-- Every raw byte incurs a phase test, a transition and one output cons.
At a sign slot the scanner also reads and advances its truth-bit stream. -/
def scan (q : Phase) (flags : Word) : Word → Meter Word
  | [] => ⟨[],1⟩
  | b::bs => if q=.sign then
      let rest := scan (next q b) flags.tail bs
      ⟨flags.headD false::rest.value,5+rest.work⟩
    else
      let rest := scan (next q b) flags bs
      ⟨false::rest.value,3+rest.work⟩

private def queue : Mealy.Code Word where
  first := []
  step bits _ := bits.tail
  emit bits _ := bits.headD false

private theorem scan_value (q : Phase) (flags x : Word) :
    (scan q flags x).value=Mealy.transform (lift queue) (q,flags) x := by
  induction x generalizing q flags with
  | nil => rfl
  | cons b bs ih =>
    by_cases sign : q=.sign <;> simp [scan,sign,Mealy.transform,lift,queue,ih]

theorem scan_spec (q : Phase) (flags x : Word) :
    (scan q flags x).value.length=x.length ∧ (scan q flags x).work≤5*x.length+1 := by
  induction x generalizing q flags with
  | nil => exact ⟨rfl,by rfl⟩
  | cons b bs ih =>
    by_cases sign : q=.sign
    · subst q
      have h:=ih (next .sign b) flags.tail
      simp only [scan,if_true,List.length_cons,h.1,true_and]
      omega
    · have h:=ih (next q b) flags
      simp only [scan,sign,if_false,List.length_cons,h.1,true_and]
      omega

def emit (x : Word) (p : Packed) (v : Vector Bool p.names.length) : Meter Word :=
  let flags := collect v p.formula
  let raw := scan .top flags.value x
  ⟨raw.value,1+flags.work+raw.work⟩

theorem emit_length (x : Word) (p : Packed) (v : Vector Bool p.names.length) :
    (emit x p v).value.length=x.length := (scan_spec ..).1

theorem emit_work (x : Word) (p : Packed) (v : Vector Bool p.names.length) (parsed : parse x=some p) :
    (emit x p v).work≤9*x.length+3 := by
  have a:=(collect_spec v p.formula).2
  have b:=(scan_spec .top (collect v p.formula).value x).2
  have c:=(parameter_bounds x p parsed).2.2
  change 1+(collect v p.formula).work+(scan .top (collect v p.formula).value x).work ≤ _
  omega

private theorem queue_trace (t : BinarySATGrammar.Tape) : Trace queue (t.map Prod.snd) t [] := by
  induction t with
  | nil => exact .nil _
  | cons a t ih => exact .cons rfl ih

private def noteAll (R : BinarySATRaw.Formula) (a : ℕ→Bool) : MarkedFormula :=
  R.map (List.map (fun l=>(l,truth a (BinarySATRaw.value l))))

private theorem marked_full (R : BinarySATRaw.Formula) (a : ℕ→Bool) :
    marked R (full R a)=noteAll R a := by
  apply List.ext_getElem
  · simp [marked,noteAll]
  · intro j hj hj'
    apply List.ext_getElem
    · simp [marked,notes,noteAll]
    · intro k hk hk'
      simp [marked,notes,noteAll,full,List.get_eq_getElem]

private theorem raw_truths (R : BinarySATRaw.Formula) (a : ℕ→Bool) :
    ((marked R (full R a)).flatMap signs).map Prod.snd=truths (BinarySATRaw.meaning R) a := by
  rw [marked_full]
  simp [noteAll,signs,truths,truth,BinarySATRaw.meaning,List.map_flatMap,List.flatMap_map,List.map_map,
    Function.comp_def]

theorem scan_code (R : BinarySATRaw.Formula) (a : ℕ→Bool) :
    (scan .top (truths (BinarySATRaw.meaning R) a) (BinarySATRaw.code R)).value =
      VerifierMaskRigidity.fullMask (BinarySATRaw.code R) a := by
  let F:=marked R (full R a)
  have input : (formTape F).map Prod.fst=BinarySATRaw.code R := by rw [input_formula,erased]
  have trace := (framed queue _ [] F (queue_trace (F.flatMap signs))).word
  rw [input] at trace
  rw [scan_value,←raw_truths,VerifierMaskRigidity.fullMask_code]
  exact trace

private theorem truths_relabel (F : CNF α) (f : α→β) (a : β→Bool) :
    truths (F.relabel f) a=truths F (a ∘ f) := by
  simp [truths,CNF.relabel,CNF.Clause.relabel,List.flatMap_map,List.map_map,Function.comp_def]

private theorem aligned (F : CNF ℕ) (v : Fin (pack F).names.length→Bool) :
    truths (pack F).formula v=truths F (extend (pack F) v) := by
  calc
    _=truths ((pack F).formula.relabel (pack F).names.get) (extend (pack F) v) := by
      rw [truths_relabel]
      change truths _ v=truths _ (restrict (pack F) (extend (pack F) v))
      rw [restrict_extend]
    _=_ := congrArg (fun f=>truths f (extend (pack F) v)) (restore F)

/-- Word equality holds for every dense valuation, including nonsatisfying
ones, and for every accepted numeric spelling of the original clauses. -/
theorem emit_eq (x : Word) (p : Packed) (v : Vector Bool p.names.length) (parsed : parse x=some p) :
    (emit x p v).value=VerifierMaskRigidity.fullMask x (extend p v.get) := by
  obtain ⟨F,raw,rfl⟩:=(parse_eq x p).mp parsed
  obtain ⟨R,rfl,rfl⟩:=(BinarySATRaw.parse_iff _ _).mp raw
  simp only [emit,(collect_spec _ _).1,aligned,scan_code]

/-- A dense satisfying vector produces a certificate for the original raw verifier. -/
theorem emit_accepts (x : Word) (p : Packed) (v : Vector Bool p.names.length) (parsed : parse x=some p)
    (model : p.formula.eval v.get=true) : BinarySATVerifier.accepts x (emit x p v).value=true := by
  rw [emit_eq x p v parsed]
  obtain ⟨F,raw,rfl⟩ := (parse_eq x p).mp parsed
  apply VerifierMaskRigidity.fullMask_accepts x F raw
  rw [←HotReadout.violations_zero,extend_energy]
  exact (HotReadout.violations_zero _ _).mpr model

end PhysicalPnp.VerifierMaskHornEmit
