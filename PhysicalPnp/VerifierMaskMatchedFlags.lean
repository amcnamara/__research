import PhysicalPnp.VerifierMaskHornPaddingMassNative
import PhysicalPnp.VerifierMaskHornRepeatMass

/-! Two signed unit clauses address numeric name zero through the same
noncanonical digit string. Changing only the second sign changes the SAT
answer. Both members have the identical public sign-slot vector before
and after the ordinary native padding writer. -/
namespace PhysicalPnp.VerifierMaskMatchedFlags

open Std.Sat
open BinarySATRaw (code clauseCode meaning value digitsCode)
open VerifierMaskSlots (slots next)
open VerifierMaskSlotSuperposition (h born born_count)
open VerifierProjectionLine (Fiber)
open VerifierMaskHornPadding (records block)
open VerifierMaskHornPaddingMass (GoodFlags Fixed compatibleCount name)
open VerifierMaskRigidity (Flags Supported full)
open private frame framed_bits_length from PhysicalPnp.HistoryCNF

def spelling (n : ℕ) (b : Bool) : BinarySATRaw.Formula := [[(List.replicate n false,true)],[(List.replicate n false,b)]]
def raw (n : ℕ) (b : Bool) : Word := code (spelling n b)
def file (n : ℕ) (b : Bool) := VerifierMaskHornRepeat.pad (raw n b)

private theorem zeroName (n : ℕ) : (List.replicate n false).foldr Nat.bit 0=0 := by
  induction n with | zero=>rfl | succ n ih=>rw [List.replicate_succ,List.foldr_cons,ih]; rfl

theorem raw_parsed (n : ℕ) (b : Bool) : HistoryCNF.parse (raw n b)=some [[(0,true)],[(0,b)]] := by
  rw [raw,BinarySATRaw.parse_code]
  simp [meaning,value,spelling,zeroName]

theorem file_parsed (n : ℕ) (b : Bool) : HistoryCNF.parse (file n b)=
    some (List.replicate (raw n b).length (block (0:ℕ))++[[(0,true)],[(0,b)]]) := by
  rw [file,VerifierMaskHornRepeat.parse_pad,raw_parsed]; rfl

theorem raw_length (n : ℕ) (b : Bool) : (raw n b).length=11+4*n := by
  rw [raw,SpectralRawFormula.code_length]
  simp [spelling,SpectralRawFormula.digitCount]
  omega

theorem file_length (n : ℕ) (b : Bool) : (file n b).length=15*(11+4*n) := by
  rw [file,VerifierMaskHornRepeat.pad_length,raw_length]

theorem raw_answer (n : ℕ) (b : Bool) : HistoryCNF.binarySATLanguage (raw n b)=b := by
  apply Bool.eq_iff_iff.mpr
  rw [HistoryCNF.binarySATLanguage_correct]
  constructor
  · rintro ⟨F,pr,a,sat⟩
    obtain rfl : F=[[(0,true)],[(0,b)]] := Option.some.inj (pr.symm.trans (raw_parsed n b))
    cases value_:a 0 <;> cases b <;> simp_all [CNF.eval,CNF.Clause.eval]
  · rintro rfl
    exact ⟨_,raw_parsed n true,fun _=>true,by decide⟩

theorem answer (n : ℕ) (b : Bool) : HistoryCNF.binarySATLanguage (file n b)=b :=
  (VerifierMaskHornRepeat.answer (raw n b)).trans (raw_answer n b)

/-- The source prefix ends just before the second sign. Its suffix contains
only that sign's digits and the two closing delimiters. -/
def before (n : ℕ) : Word := (true::clauseCode [(List.replicate n false,true)])++[true,true]
def after (n : ℕ) : Word := digitsCode (List.replicate n false)++[false,false]

theorem raw_split (n : ℕ) (b : Bool) : raw n b=before n++b::after n := by
  simp [raw,spelling,code,before,after,clauseCode,frame,BinarySATRaw.literalCode,List.append_assoc]

theorem before_length (n : ℕ) : (before n).length=7+2*n := by
  simp [before,clauseCode,frame,BinarySATRaw.literalCode,digitsCode,framed_bits_length]
  omega

theorem raw_at_sign (n : ℕ) (b : Bool) : (raw n b)[7+2*n]?=some b := by
  rw [raw_split,←before_length,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]; rfl

def fileBefore (n : ℕ) := (List.replicate (11+4*n) VerifierMaskHornRepeat.packet).flatten++before n

theorem file_split (n : ℕ) (b : Bool) : file n b=fileBefore n++b::after n := by
  unfold file VerifierMaskHornRepeat.pad VerifierMaskHornRepeat.pump fileBefore
  rw [raw_length n b,raw_split,List.append_assoc]

theorem fileBefore_length (n : ℕ) : (fileBefore n).length=14*(11+4*n)+(7+2*n) := by
  simp [fileBefore,List.length_flatten,VerifierMaskHornRepeat.packet_length,before_length,Nat.mul_comm]

theorem file_at_sign (n : ℕ) (b : Bool) : (file n b)[14*(11+4*n)+(7+2*n)]?=some b := by
  rw [file_split,←fileBefore_length,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]; rfl

private theorem slots_join (q : VerifierMaskSlots.Phase) (u v : Word) :
    slots q (u++v)=slots q u++slots (u.foldl next q) v := by
  induction u generalizing q with
  | nil=>simp [slots]
  | cons b u ih=>simp [slots,ih]

private theorem past_digits (ds : Word) : (digitsCode ds).foldl next .tag=.clause := by
  induction ds with
  | nil=>rfl
  | cons b ds ih=>exact ih

private theorem past_clause (c : List BinarySATRaw.Literal) : (clauseCode c).foldl next .clause=.top := by
  induction c with
  | nil=>rfl
  | cons l c ih=>
    change (digitsCode l.1++clauseCode c).foldl next .tag=.top
    rw [List.foldl_append,past_digits,ih]

private theorem past_records (R : BinarySATRaw.Formula) : (records R).foldl next .top=.top := by
  induction R with
  | nil=>rfl
  | cons c R ih=>
    change ((true::clauseCode c)++records R).foldl next .top=.top
    rw [List.foldl_append]
    change (records R).foldl next ((clauseCode c).foldl next .clause)=.top
    rw [past_clause,ih]

theorem raw_slots (n : ℕ) (b : Bool) : slots .top (raw n b)=slots .top (raw n true) := by
  have atSign:(before n).foldl next .top=.sign := by
    rw [before,List.foldl_append]
    change [true,true].foldl next ((clauseCode [(List.replicate n false,true)]).foldl next .clause)=.sign
    rw [past_clause]; rfl
  rw [raw_split n b,raw_split n true,slots_join,slots_join,atSign]
  rfl

theorem file_slots (n : ℕ) (b : Bool) : slots .top (file n b)=slots .top (file n true) := by
  unfold file
  simp only [VerifierMaskHornRepeat.pad_records,raw_length,slots_join,past_records]
  rw [raw_slots n b]

theorem raw_h (n : ℕ) (b : Bool) : h (raw n b)=2 := by
  have t:=VerifierMaskHornPaddingMass.records_count (spelling n b) (code [])
  rw [VerifierMaskHornPadding.concat,List.append_nil] at t
  exact t

theorem file_h (n : ℕ) (b : Bool) : h (file n b)=4*(11+4*n)+2 := by
  rw [file,VerifierMaskHornRepeat.slots_pad,raw_length,raw_h]

private def marks (n : ℕ) (b : Bool) : Flags (spelling n b) := fun _ _=>true

private theorem unit_length (n : ℕ) (b : Bool) (j : Fin (spelling n b).length) :
    ((spelling n b).get j).length=1 := by
  change Fin 2 at j
  fin_cases j <;> rfl

private theorem forced (n : ℕ) (b : Bool) (f : Flags (spelling n b)) (a : ℕ→Bool) (hit : Supported _ a f) :
    f=marks n b := by
  funext j i
  obtain ⟨k,on_⟩:=hit.1 j
  have eq:k=i := by apply Fin.ext; have := i.isLt; have := k.isLt; have len:=unit_length n b j; omega
  exact eq ▸ on_

private theorem yes_marks (n : ℕ) : Supported (spelling n true) (fun _=>true) (marks n true) := by
  constructor
  · intro j
    have pos:0<((spelling n true).get j).length := by rw [unit_length]; decide
    exact ⟨⟨0,pos⟩,rfl⟩
  · intro j
    change Fin 2 at j
    fin_cases j <;> intro i _ <;> change Fin 1 at i <;> fin_cases i <;> rfl

/-- Every accepting occurrence mask forces variable zero to true. -/
theorem forces_zero (n : ℕ) (b : Bool) (f : Flags (spelling n b)) (a : ℕ→Bool) (hit : Supported _ a f) :
    a 0=true := by
  have same:=forced n b f a hit
  have on_:f (0 : Fin 2) (0 : Fin 1)=true := by rw [same]; rfl
  have live:=hit.2 (0 : Fin 2) (0 : Fin 1) on_
  change (a ((List.replicate n false).foldr Nat.bit 0) == true)=true at live
  simpa only [zeroName,beq_iff_eq] using live

theorem raw_yes (n : ℕ) : Nat.card (Fiber (raw n true) true)=1 := by
  rw [raw,←VerifierMaskHornPaddingMass.flag_card]
  haveI : Unique (GoodFlags (spelling n true)) :=
    ⟨⟨⟨marks n true,fun _=>true,yes_marks n⟩⟩,
      fun f=>Subtype.ext (f.property.elim (fun a ha=>forced n true f.val a ha))⟩
  exact Nat.card_unique

theorem compatible_true (n : ℕ) : compatibleCount [] (spelling n true)=1 := by
  haveI : IsEmpty (Fixed [] false (spelling n true)) := ⟨fun f=>by
    obtain ⟨a,no,hit⟩:=f.property
    change a 0=false at no
    have yes:=forces_zero n true f.val a hit
    simp [no] at yes⟩
  haveI : Unique (Fixed [] true (spelling n true)) :=
    ⟨⟨⟨marks n true,fun _=>true,rfl,yes_marks n⟩⟩,
      fun f=>Subtype.ext (f.property.elim (fun a ha=>forced n true f.val a ha.2))⟩
  simp [compatibleCount,Nat.card_unique]

private theorem zero_of_no (x : Word) (no : HistoryCNF.binarySATLanguage x=false) : Nat.card (Fiber x true)=0 := by
  rw [VerifierMaskEntropy.card_fiber,List.length_eq_zero_iff]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro w mem
  have hit := (VerifierMaskSlots.mem_iff x w).mp mem
  have yes := (BinarySATGrammar.sat_iff x).mpr ⟨w,(BinarySATMembership.accepts_iff x w).mp hit⟩
  simp [no] at yes

theorem raw_no (n : ℕ) : Nat.card (Fiber (raw n false) true)=0 := zero_of_no _ (raw_answer n false)

theorem file_yes (n : ℕ) : Nat.card (Fiber (file n true) true)=3^(11+4*n) := by
  have eq:=VerifierMaskHornRepeat.repeated_exact (spelling n true)
  change Nat.card (Fiber (file n true) true)=3^(raw n true).length*compatibleCount [] (spelling n true) at eq
  simpa only [compatible_true,Nat.mul_one,raw_length] using eq

theorem file_no (n : ℕ) : Nat.card (Fiber (file n false) true)=0 := zero_of_no _ (answer n false)

theorem raw_born_true (n : ℕ) : born (raw n true)=1/4 := by rw [born_count,raw_yes,raw_h]; norm_num

theorem raw_born_false (n : ℕ) : born (raw n false)=0 := by rw [born_count,raw_no]; simp

theorem born_true (n : ℕ) : born (file n true)=(3/16:ℝ)^(11+4*n)/4 := by
  rw [born_count,file_yes,file_h,Nat.cast_pow,Nat.cast_ofNat,pow_add (2:ℝ),pow_mul,div_pow]; ring

theorem born_false (n : ℕ) : born (file n false)=0 := by rw [born_count,file_no]; simp

end PhysicalPnp.VerifierMaskMatchedFlags
