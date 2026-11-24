import PhysicalPnp.VerifierMaskParityRepair
import PhysicalPnp.BinarySATMembership
import PhysicalPnp.VerifierMaskParityWriter

/-! The public unsigned spelling retains every digit, even a redundant high
zero. Each literal occurrence has a physical sign-bit position in the
original framed word. Marking literal occurrences uses those same positions. -/
namespace PhysicalPnp.VerifierMaskParityLayout

open Std.Sat BinarySATGrammar
open private input_formula erase chosen choices agreement chosen_iff marked_formula from PhysicalPnp.BinarySATGrammar

abbrev Shape := List (List Word)
abbrev Occ (S : Shape) := (j : Fin S.length) × Fin (S.get j).length

def digits (S : Shape) (o : Occ S) := (S.get o.1).get o.2
def name (S : Shape) (o : Occ S) := (digits S o).foldr Nat.bit 0

def rowOcc (S : Shape) (j : Fin S.length) : List (Occ S) :=
  (List.finRange (S.get j).length).map (Sigma.mk j)

def ordered (S : Shape) := (List.finRange S.length).flatMap (rowOcc S)

theorem occurs (S : Shape) (o : Occ S) : o∈ordered S := by
  rcases o with ⟨j,i⟩
  exact List.mem_flatMap.mpr ⟨j,List.mem_finRange j,List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩⟩

def keys (S : Shape) := (ordered S).map (name S)
def site (S : Shape) (o : Occ S) : Fin (keys S).length :=
  ⟨(keys S).idxOf (name S o),List.idxOf_lt_length_iff.mpr (List.mem_map_of_mem (occurs S o))⟩

theorem key_site (S : Shape) (o : Occ S) : (keys S).get (site S o)=name S o := by
  simp [site]

def extend (S : Shape) (a : Fin (keys S).length→Bool) (v : ℕ) :=
  if h : (keys S).idxOf v<(keys S).length then a ⟨_,h⟩ else false

theorem extend_site (S : Shape) (a : Fin (keys S).length→Bool) (o : Occ S) :
    extend S a (name S o)=a (site S o) := by
  have ok : (keys S).idxOf (name S o)<(keys S).length := (site S o).isLt
  rw [extend,dif_pos ok]; rfl

def filled (S : Shape) (sign : Occ S→Bool) : BinarySATRaw.Formula :=
  (List.finRange S.length).map (fun j=>(rowOcc S j).map (fun o=>(digits S o,sign o)))

def typed (S : Shape) (sign : Occ S→Bool) : CNF (Fin (keys S).length) :=
  (List.finRange S.length).map (fun j=>(rowOcc S j).map (fun o=>(site S o,sign o)))

theorem meaning (S : Shape) (sign : Occ S→Bool) :
    (typed S sign).relabel (keys S).get=BinarySATRaw.meaning (filled S sign) := by
  simp [typed,filled,CNF.relabel,CNF.Clause.relabel,BinarySATRaw.meaning,
    BinarySATRaw.value,List.map_map,Function.comp_def,key_site,name]
  intro _ o _; exact key_site S o

inductive Tag (O : Type)
  | fixed (b : Bool) | hole (o : O)
  deriving DecidableEq

def tagFrame (emit : α→List (Tag O)) : List α→List (Tag O)
  | []=>[.fixed false]
  | a::as=>.fixed true::(emit a++tagFrame emit as)

private def digitTags (ds : Word) : List (Tag O) := tagFrame (fun b=>[.fixed b]) ds
private def litTags (S : Shape) (o : Occ S) := Tag.hole o::digitTags (digits S o)
private def rowTags (S : Shape) (j : Fin S.length) := tagFrame (litTags S) (rowOcc S j)
def tags (S : Shape) := tagFrame (rowTags S) (List.finRange S.length)

private theorem inside (emit : α→List (Tag O)) (ls : List α) (a : α) (h : a∈ls)
    (o : Tag O) (c : o∈emit a) : o∈tagFrame emit ls := by
  induction ls with
  | nil=>simp at h
  | cons t ts ih=>
    rcases List.mem_cons.mp h with rfl|tail
    · simp [tagFrame,c]
    · simp [tagFrame,ih tail]

theorem contains (S : Shape) (o : Occ S) : Tag.hole o∈tags S := by
  rcases o with ⟨j,i⟩
  apply inside _ _ j (List.mem_finRange j)
  apply inside _ _ ⟨j,i⟩ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
  exact List.mem_cons_self

def port (S : Shape) (o : Occ S) : Fin (tags S).length :=
  ⟨(tags S).idxOf (.hole o),List.idxOf_lt_length_iff.mpr (contains S o)⟩

theorem at_port (S : Shape) (o : Occ S) : (tags S).get (port S o)=.hole o := by simp [port]

def on (sign : O→Bool) : Tag O→Bool | .fixed b=>b | .hole o=>sign o
def flag (f : O→Bool) : Tag O→Bool | .fixed _=>false | .hole o=>f o

def word (S : Shape) (s : Occ S→Bool) : Word := (tags S).map (on s)
def mask (S : Shape) (f : Occ S→Bool) : Word := (tags S).map (flag f)

private def noted (S : Shape) (s f : Occ S→Bool) : MarkedFormula :=
  (List.finRange S.length).map (fun j=>(rowOcc S j).map (fun o=>((digits S o,s o),f o)))

private theorem frameT (emit : α→List (Tag O)) (make : α→β) (out : β→Tape)
    (g : Tag O→Bool×Bool) (fixed : ∀v,g (.fixed v)=(v,false))
    (agree_ : ∀i,(emit i).map g=out (make i)) (ls : List α) :
    (tagFrame emit ls).map g=frameTape out (ls.map make) := by
  induction ls with
  | nil=>simp [tagFrame,frameTape,fixed]
  | cons a ls ih=>simp [tagFrame,frameTape,fixed,agree_,ih]

private theorem paired (S : Shape) (s f : Occ S→Bool) :
    (tags S).map (fun t=>(on s t,flag f t))=formTape (noted S s f) := by
  let g (t : Tag (Occ S)) := (on s t,flag f t)
  have ds (v : Word) : (digitTags v).map g=digitTape v := by
    simpa only [digitTags,digitTape,List.map_id] using
      frameT (fun b:Bool=>[Tag.fixed b]) id (fun b=>[(b,false)]) g (fun _=>rfl) (fun _=>rfl) v
  have lit (o : Occ S) : (litTags S o).map g=litTape ((digits S o,s o),f o) :=
    congrArg (List.cons (s o,f o)) (ds _)
  apply frameT _ _ clauseTape g (fun _=>rfl)
  intro j
  exact frameT _ _ litTape g (fun _=>rfl) lit (rowOcc S j)

theorem word_eq (S : Shape) (s : Occ S→Bool) : word S s=BinarySATRaw.code (filled S s) := by
  have h:=congrArg (List.map Prod.fst) (paired S s (fun _=>false))
  rw [input_formula] at h
  simpa [word,erase,filled,noted,List.map_map,Function.comp_def] using h

theorem read_port (S : Shape) (s : Occ S→Bool) (o : Occ S) :
    VerifierMaskParityWriter.bitAt (word S s) (port S o)=s o := by
  let j : Fin (word S s).length:=⟨(port S o).val,by simp [word]⟩
  have h:=VerifierMaskParityWriter.bitAt_fin (word S s) j
  have bit := congrArg (on s) (at_port S o)
  simpa [word,j,List.get_eq_getElem] using h.trans (by simpa only [word,List.getElem_map,j] using bit)

theorem accepts (S : Shape) (s : Occ S→Bool) (a : Fin (keys S).length→Bool)
    (sat : (typed S s).eval a=true) :
    BinarySATVerifier.accepts (word S s) (mask S (fun o=>a (site S o) == s o))=true := by
  let f (o : Occ S):=a (site S o) == s o
  let T:=formTape (noted S s f)
  have h:=paired S s f
  have inp : T.map Prod.fst=word S s := by
    simpa [T,word,List.map_map,Function.comp_def] using congrArg (List.map Prod.fst) h.symm
  have cert : T.map Prod.snd=mask S f := by
    simpa [T,mask,List.map_map,Function.comp_def] using congrArg (List.map Prod.snd) h.symm
  have clauses : ∀j : Fin S.length,∃o∈rowOcc S j,f o=true := by
    simpa [typed,CNF.eval,CNF.Clause.eval,List.all_eq_true,List.any_eq_true,f] using sat
  have cov : Covered (noted S s f) := by
    intro c hc
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hc
    obtain ⟨o,ho,hit⟩:=clauses j
    exact List.any_eq_true.mpr ⟨_,List.mem_map_of_mem ho,hit⟩
  have same : Consistent (choices (noted S s f)) := by
    apply (agreement _).mpr
    refine ⟨extend S a,(chosen_iff _ _).mpr ?_⟩
    intro c hc l hl yes
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hc
    obtain ⟨o,_,rfl⟩:=List.mem_map.mp hl
    exact (extend_site S a o).trans (beq_iff_eq.mp yes)
  change BinarySATVerifier.accepts (word S s) (mask S f)=true
  rw [BinarySATMembership.accepts_iff,←inp,←cert]
  refine ⟨by simp,decide_eq_true ?_,?_⟩
  · change run .top ((T.map Prod.fst).zip (T.map Prod.snd))=.done
    have zip : (T.map Prod.fst).zip (T.map Prod.snd)=T := by simp [List.zip_map']
    rw [zip]; exact (run_iff _).mpr ⟨_,rfl,cov⟩
  · change Consistent (chosen (formTape (noted S s f)))
    rw [marked_formula]; exact same

def unsigned (R : BinarySATRaw.Formula) : Shape := R.map (List.map Prod.fst)

def original (R : BinarySATRaw.Formula) (o : Occ (unsigned R)) : Bool :=
  let j : Fin R.length:=⟨o.1.val,by simpa [unsigned] using o.1.isLt⟩
  let i : Fin (R.get j).length:=⟨o.2.val,by simpa [unsigned,j] using o.2.isLt⟩
  ((R.get j).get i).2

theorem filled_unsigned (R : BinarySATRaw.Formula) : filled (unsigned R) (original R)=R := by
  apply List.ext_getElem
  · simp [filled,unsigned]
  · intro j hj hj'
    apply List.ext_getElem
    · simp [filled,rowOcc,unsigned]
    · intro i hi hi'
      simp [filled,rowOcc,digits,original,unsigned,List.get_eq_getElem]

theorem all_spellings (x : Word) (F : CNF ℕ) (parsed : HistoryCNF.parse x=some F) :
    ∃S : Shape,∃s : Occ S→Bool,word S s=x := by
  obtain ⟨R,rfl,_⟩:=(BinarySATRaw.parse_iff _ _).mp parsed
  exact ⟨unsigned R,original R,(word_eq _ _).trans (congrArg BinarySATRaw.code (filled_unsigned R))⟩

end PhysicalPnp.VerifierMaskParityLayout
