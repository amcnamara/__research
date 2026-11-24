import PhysicalPnp.BinarySATRaw
import PhysicalPnp.FixedSearchLast

/-! Repeated tautological rows on the first r numeric names. The raw
transformation prepends complete clause records without inspecting its suffix,
including when the suffix is a malformed public word. -/
namespace PhysicalPnp.VerifierMaskHornPadding
open Std.Sat
open BinarySATRaw (code clauseCode meaning value)
open private frame unframe readLiteral framed_bits_length from PhysicalPnp.HistoryCNF
open private frame_decode literal_decode from PhysicalPnp.BinarySATRaw
open private numeral from PhysicalPnp.FixedSearchLast

def block (i : α) : CNF.Clause α := [(i,true),(i,true),(i,false),(i,false)]
def rows (r : ℕ) : CNF ℕ := (List.range r).map block
def rawRows (r : ℕ) : BinarySATRaw.Formula := (List.range r).map (fun i=>block i.bits)
def «prefix» (r : ℕ) : Word := (List.range r).flatMap (fun i=>true :: clauseCode (block i.bits))
def pad (r : ℕ) (x : Word) := «prefix» r ++ x

theorem meaning_rawRows (r : ℕ) : meaning (rawRows r)=rows r := by
  simp [rawRows,rows,meaning,List.map_map,Function.comp_def,block,value,numeral]

def records (R : BinarySATRaw.Formula) := R.flatMap (fun c=>true::clauseCode c)

theorem prefix_eq (r : ℕ) : «prefix» r=records (rawRows r) := by
  simp [«prefix»,records,rawRows,List.flatMap_map,Function.comp_def]

theorem concat (R T : BinarySATRaw.Formula) : records R ++ code T=code (R++T) := by
  induction R with
  | nil=>rfl
  | cons c R ih=>
    change (true::(clauseCode c ++ records R))++code T=true::(clauseCode c ++ code (R++T))
    simp [List.append_assoc,ih]

theorem pad_code (r : ℕ) (R : BinarySATRaw.Formula) : pad r (code R)=code (rawRows r++R) := by
  rw [pad,prefix_eq,concat]

private theorem head_iff (c : List BinarySATRaw.Literal) (x : Word) (F : CNF ℕ) :
    HistoryCNF.parse ((true :: clauseCode c) ++ x)=some F ↔
      ∃G,HistoryCNF.parse x=some G ∧ F=c.map value::G := by
  constructor
  · intro ok
    obtain ⟨R,h,rfl⟩:=(BinarySATRaw.parse_iff _ _).1 ok
    cases R with
    | nil=>simp [code,frame] at h
    | cons d T=>
      have first : clauseCode c++x=clauseCode d++code T := List.cons.inj h |>.2
      have same:=congrArg (unframe readLiteral) first
      change unframe readLiteral (frame BinarySATRaw.literalCode c++x)=unframe readLiteral (frame BinarySATRaw.literalCode d++code T) at same
      rw [frame_decode _ _ _ literal_decode c x,frame_decode _ _ _ literal_decode d (code T)] at same
      obtain ⟨names,tail⟩:=Prod.mk.inj (Option.some.inj same)
      exact ⟨meaning T,tail ▸ BinarySATRaw.parse_code T,by simp [meaning,names]⟩
  · rintro ⟨G,parsed,rfl⟩
    obtain ⟨T,rfl,rfl⟩:=(BinarySATRaw.parse_iff _ _).1 parsed
    exact BinarySATRaw.parse_code (c::T)

private theorem head_parse (c : List BinarySATRaw.Literal) (x : Word) :
    HistoryCNF.parse ((true :: clauseCode c) ++ x)=(HistoryCNF.parse x).map (List.cons (c.map value)) := by
  cases act : HistoryCNF.parse x with
  | some G=>exact (head_iff c x _).2 ⟨_,act,rfl⟩
  | none=>
    cases received : HistoryCNF.parse ((true::clauseCode c)++x) with
    | none=>rfl
    | some F=>
      obtain ⟨G,found,_⟩:=(head_iff _ _ _).1 received
      simp [act] at found

theorem parse_records (R : BinarySATRaw.Formula) (x : Word) :
    HistoryCNF.parse (records R ++ x)=(HistoryCNF.parse x).map (meaning R ++ ·) := by
  induction R with
  | nil=>simp [records,meaning,Option.map_id_fun]
  | cons c R ih=>
    change HistoryCNF.parse (((true::clauseCode c)++records R)++x)=_
    rw [List.append_assoc,head_parse,ih,Option.map_map]
    rfl

theorem parse_pad (r : ℕ) (x : Word) :
    HistoryCNF.parse (pad r x)=(HistoryCNF.parse x).map (rows r ++ ·) := by
  rw [pad,prefix_eq,parse_records,meaning_rawRows]

@[simp] theorem block_eval (i : α) (v : α→Bool) : CNF.Clause.eval v (block i)=true := by
  cases h : v i <;> simp [block,CNF.Clause.eval,h]

@[simp] theorem rows_eval (r : ℕ) (v : ℕ→Bool) : (rows r).eval v=true := by
  apply List.all_eq_true.mpr
  rintro c hc
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp hc
  exact block_eval i v

theorem answer (r : ℕ) (x : Word) : HistoryCNF.binarySATLanguage (pad r x)=HistoryCNF.binarySATLanguage x := by
  apply Bool.eq_iff_iff.mpr
  simp only [HistoryCNF.binarySATLanguage_correct,HistoryCNF.BinarySAT,parse_pad]
  cases h : HistoryCNF.parse x <;> simp [CNF.eval_append]

theorem strip (r : ℕ) (x : Word) : (pad r x).drop («prefix» r).length=x := List.drop_left

theorem block_length (i : ℕ) : (true::clauseCode (block i.bits)).length=14+8*i.size := by
  simp only [block,clauseCode,frame,BinarySATRaw.literalCode,BinarySATRaw.digitsCode,
    List.length_cons,List.length_append,List.length_nil,framed_bits_length,Nat.size_eq_bits_len]
  omega

theorem length_bound (r : ℕ) (x : Word) : (pad r x).length≤x.length+r*(14+8*r.size) := by
  have bound (is_ : List ℕ) (below : ∀i∈is_,i≤r) :
      (is_.flatMap (fun i=>true::clauseCode (block i.bits))).length≤is_.length*(14+8*r.size) := by
    induction is_ with
    | nil=>simp
    | cons i is_ ih=>
      rw [List.flatMap_cons,List.length_append,block_length,List.length_cons,Nat.succ_mul is_.length (14+8*r.size)]
      have z:=Nat.size_le_size (below i (by simp))
      have h:=ih (fun j hj=>below j (by simp [hj]))
      omega
  have h:=bound (List.range r) (fun i hi=>(List.mem_range.mp hi).le)
  calc
    (pad r x).length=(«prefix» r).length+x.length := List.length_append
    _≤r*(14+8*r.size)+x.length := Nat.add_le_add_right (by simpa [«prefix»] using h) _
    _=x.length+r*(14+8*r.size) := Nat.add_comm ..

end PhysicalPnp.VerifierMaskHornPadding
