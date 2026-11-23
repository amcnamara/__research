import PhysicalPnp.BinarySATRaw
import PhysicalPnp.BinarySATScanner

/-! A synchronized certificate may select several true literals per clause.
Checking consistency of all selected numeric indices suffices for every
input string handled by the original parser. -/
namespace PhysicalPnp.BinarySATGrammar

open Std.Sat
open BinarySATRaw (value)
open private frame from PhysicalPnp.HistoryCNF

private def erase (F : MarkedFormula) : BinarySATRaw.Formula := F.map (List.map Prod.fst)

private theorem input_frame (emit : α→Tape) (out : β→Word) (f : α→β)
    (input : ∀ a,(emit a).map Prod.fst=out (f a)) (s : List α) :
    (frameTape emit s).map Prod.fst=frame out (s.map f) := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [frameTape,frame,input,ih]

private theorem input_lit (l : Marked) : (litTape l).map Prod.fst=BinarySATRaw.literalCode l.1 := by
  have eq := input_frame (fun b : Bool => [(b,false)]) (fun b => [b]) id (fun _ => rfl) l.1.1
  simpa only [litTape,List.map_cons,List.map_id,digitTape,BinarySATRaw.literalCode,BinarySATRaw.digitsCode] using congrArg (List.cons l.1.2) eq

private theorem input_formula (F : MarkedFormula) : (formTape F).map Prod.fst=BinarySATRaw.code (erase F) :=
  input_frame clauseTape BinarySATRaw.clauseCode (List.map Prod.fst)
    (input_frame litTape BinarySATRaw.literalCode Prod.fst input_lit) F

private def chosen (t : Tape) := selected (t.map Prod.fst) (t.map Prod.snd)
private def entry (l : Marked) : List (ℕ × Bool) := if l.2 then [value l.1] else []
private def choices (F : MarkedFormula) := F.flatMap (List.flatMap entry)

private theorem digit_prefix (ds : Word) (t : Tape) : digits ((digitTape ds++t).map Prod.fst)=ds := by
  induction ds with
  | nil => rfl
  | cons b bs ih => exact congrArg (List.cons b) ih

private theorem digit_marks (ds : Word) (t : Tape) : chosen (digitTape ds++t)=chosen t := by
  induction ds with
  | nil => rfl
  | cons b bs ih => exact ih

private theorem lit_marks (l : Marked) (t : Tape) : chosen (litTape l++t)=entry l++chosen t := by
  change (if l.2 then [(address ((digitTape l.1.1++t).map Prod.fst),l.1.2)] else [])++chosen (digitTape l.1.1++t)=_
  simp only [address,digit_prefix,digit_marks,entry,value]

private theorem frame_marks (emit : α→Tape) (collect : α→List (ℕ × Bool))
    (read : ∀a t,chosen (emit a++t)=collect a++chosen t) (s : List α) (t : Tape) :
    chosen (frameTape emit s++t)=s.flatMap collect++chosen t := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change chosen ((emit a++frameTape emit s)++t)=_
    rw [List.append_assoc,read,ih,List.flatMap_cons,List.append_assoc]

private theorem marked_formula (F : MarkedFormula) : chosen (formTape F)=choices F := by
  simpa only [List.append_nil,show chosen []=[] from rfl,choices,formTape] using
    frame_marks clauseTape (List.flatMap entry) (frame_marks litTape entry lit_marks) F []

private theorem agreement (ls : List (ℕ × Bool)) : Consistent ls ↔ ∃ a : ℕ→Bool,∀ l∈ls,a l.1=l.2 := by
  constructor
  · intro ok
    refine ⟨fun n => decide ((n,true)∈ls),?_⟩
    rintro ⟨n,b⟩ mem
    cases b
    · exact decide_eq_false (fun hit => Bool.noConfusion (ok (n,false) mem (n,true) hit rfl))
    · exact decide_eq_true mem
  · rintro ⟨a,agrees⟩ i hi j hj same
    exact (agrees i hi).symm.trans ((congrArg a same).trans (agrees j hj))

private theorem eval_raw (F : BinarySATRaw.Formula) (a : ℕ→Bool) :
    (BinarySATRaw.meaning F).eval a=true ↔ ∀ c∈F,∃ l∈c,a (value l).1=(value l).2 := by
  simp [BinarySATRaw.meaning,CNF.eval,CNF.Clause.eval,List.all_eq_true,List.any_eq_true]

private theorem chosen_iff (F : MarkedFormula) (a : ℕ→Bool) :
    (∀ x∈choices F,a x.1=x.2) ↔ ∀ c∈F,∀ l∈c,l.2=true → a (value l.1).1=(value l.1).2 := by
  constructor
  · intro h c hc l hl flag
    exact h _ (List.mem_flatMap.mpr ⟨c,hc,List.mem_flatMap.mpr ⟨l,hl,by simp [entry,flag]⟩⟩)
  · intro h y hy
    obtain ⟨c,hc,member⟩ := List.mem_flatMap.mp hy
    obtain ⟨l,hl,elem⟩ := List.mem_flatMap.mp member
    cases flag : l.2 <;> simp [entry,flag] at elem
    exact elem ▸ h c hc l hl flag

private theorem sound_formula (F : MarkedFormula) (covers : Covered F) (same : Consistent (choices F)) :
    ∃ a,(BinarySATRaw.meaning (erase F)).eval a=true := by
  obtain ⟨a,matchesAll⟩ := (agreement _).mp same
  refine ⟨a,(eval_raw _ _).mpr ?_⟩
  intro c hc
  obtain ⟨ls,inF,rfl⟩ := List.mem_map.mp hc
  obtain ⟨l,inside,flag⟩ := List.any_eq_true.mp (covers ls inF)
  exact ⟨l.1,List.mem_map_of_mem inside,(chosen_iff F a).mp matchesAll ls inF l inside flag⟩

private def mark (a : ℕ→Bool) (l : BinarySATRaw.Literal) : Marked := (l,a (value l).1 == (value l).2)
private def annotate (a : ℕ→Bool) (F : BinarySATRaw.Formula) := F.map (List.map (mark a))

private theorem erase_annotate (a : ℕ→Bool) (F : BinarySATRaw.Formula) : erase (annotate a F)=F := by
  simp [erase,annotate,List.map_map,Function.comp_def,mark]

private theorem complete_formula (F : BinarySATRaw.Formula) (a : ℕ→Bool) (sat : (BinarySATRaw.meaning F).eval a=true) :
    Covered (annotate a F) ∧ Consistent (choices (annotate a F)) := by
  constructor
  · intro c hc
    obtain ⟨ls,hls,rfl⟩ := List.mem_map.mp hc
    obtain ⟨l,hl,ok⟩ := (eval_raw _ _).mp sat ls hls
    exact List.any_eq_true.mpr ⟨mark a l,List.mem_map_of_mem hl,by simp [mark,ok]⟩
  · refine (agreement _).mpr ⟨a,(chosen_iff _ _).mpr ?_⟩
    intro c hc l hl flag
    obtain ⟨ls,_,rfl⟩ := List.mem_map.mp hc
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl
    exact beq_iff_eq.mp flag

/-- Every accepted binary input admits synchronized witness flags exactly
when the existing parser returns a satisfiable CNF. Only literal-sign
positions can carry flags, and all clauses must contain a selected literal. -/
theorem sat_iff (x : Word) : HistoryCNF.binarySATLanguage x=true ↔
    ∃ w : Word,w.length=x.length ∧ valid x w=true ∧ Consistent (selected x w) := by
  rw [HistoryCNF.binarySATLanguage_correct]
  constructor
  · rintro ⟨f,parsed,a,sat⟩
    obtain ⟨F,rfl,rfl⟩ := (BinarySATRaw.parse_iff x f).mp parsed
    let T := formTape (annotate a F)
    have inp : T.map Prod.fst=BinarySATRaw.code F := (input_formula _).trans (congrArg _ (erase_annotate a F))
    rw [← inp]
    have zipped : (T.map Prod.fst).zip (T.map Prod.snd)=T := by simp [List.zip_map']
    obtain ⟨cov,consistent⟩ := complete_formula F a sat
    refine ⟨T.map Prod.snd,by simp,decide_eq_true ?_,?_⟩
    · change run .top ((T.map Prod.fst).zip (T.map Prod.snd))=.done
      rw [zipped]
      exact (run_iff T).mpr ⟨_,rfl,cov⟩
    · change Consistent (chosen T)
      exact (marked_formula _).symm ▸ consistent
  · rintro ⟨w,length,scan,same⟩
    let T := x.zip w
    obtain ⟨F,eq,cov⟩ := (run_iff T).mp (of_decide_eq_true scan)
    have inp : T.map Prod.fst=x := List.map_fst_zip length.ge
    have marks : T.map Prod.snd=w := List.map_snd_zip length.le
    have ok : Consistent (chosen T) := by simpa only [chosen,inp,marks] using same
    rw [eq,marked_formula] at ok
    have raw : x=BinarySATRaw.code (erase F) := inp.symm.trans ((congrArg (List.map Prod.fst) eq).trans (input_formula F))
    exact ⟨_,(BinarySATRaw.parse_iff _ _).mpr ⟨_,raw,rfl⟩,sound_formula F cov ok⟩

end PhysicalPnp.BinarySATGrammar
