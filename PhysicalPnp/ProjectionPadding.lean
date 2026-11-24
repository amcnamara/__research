import PhysicalPnp.BinarySATGrammar
import PhysicalPnp.HistoryWriterRecordCode

/-! The added clause contains both signs of variable zero. Its first occurrence
has k high zero digits, whose tag and data bits occupy ordinary public input sites. -/
namespace PhysicalPnp.ProjectionPadding

open Std.Sat
open HistoryWriter.RecordCode (blank tokens)
open private frame unframe readLiteral from PhysicalPnp.HistoryCNF
open private frame_decode literal_decode from PhysicalPnp.BinarySATRaw
open private digits from PhysicalPnp.HistoryWriterRecordCode

def tautology (k : ℕ) : List BinarySATRaw.Literal :=
  [(List.replicate k false,true),([],false)]

def header (k : ℕ) : Word :=
  [true,true,true] ++ blank k ++ [false,true,false,false,false]

def prepend (k : ℕ) (x : Word) : Word := header k ++ x

def record (d : ℕ) (x : Word) : Word := prepend ((x.length+2)^d) x

private theorem header_code (k : ℕ) :
    header k=true::BinarySATRaw.clauseCode (tautology k) := by
  simp [header,tautology,BinarySATRaw.clauseCode,frame,BinarySATRaw.literalCode,digits,blank,tokens]

private theorem zero_name (k : ℕ) : (List.replicate k false).foldr Nat.bit 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,ih,Nat.bit]

@[simp] theorem tautology_values (k : ℕ) :
    (tautology k).map BinarySATRaw.value=[(0,true),(0,false)] := by
  simp [tautology,BinarySATRaw.value,zero_name]

@[simp] theorem header_length (k : ℕ) : (header k).length=8+2*k := by
  have h (k : ℕ) : (blank k).length=2*k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [HistoryWriter.RecordCode.blank_add,List.length_append,ih]; change _+2=_; omega
  simp [header,h]; omega

@[simp] theorem record_length (d : ℕ) (x : Word) :
    (record d x).length=8+2*(x.length+2)^d+x.length := by simp [record,prepend]

theorem private_width (d : ℕ) (x : Word) : (x.length+2)^d≤(record d x).length := by
  rw [record_length]; omega

theorem recover (k : ℕ) (x : Word) : (prepend k x).drop (8+2*k)=x := by
  rw [←header_length,prepend,List.drop_left]

private theorem decode_clause (c : List BinarySATRaw.Literal) (tail : Word) :
    unframe readLiteral (BinarySATRaw.clauseCode c++tail)=some (c.map BinarySATRaw.value,tail) :=
  frame_decode _ _ _ literal_decode c tail

/-- The ordinary parser rejects a malformed tail even when the prefix is well formed. -/
theorem parse_iff (k : ℕ) (x : Word) (F : CNF ℕ) :
    HistoryCNF.parse (prepend k x)=some F ↔
      ∃G,HistoryCNF.parse x=some G ∧ F=[(0,true),(0,false)]::G := by
  constructor
  · intro parsed
    obtain ⟨raw,spelling,rfl⟩:=(BinarySATRaw.parse_iff _ _).mp parsed
    cases raw with
    | nil => simp [prepend,header_code,BinarySATRaw.code,frame] at spelling
    | cons c cs =>
      have first : BinarySATRaw.clauseCode (tautology k)++x=
          BinarySATRaw.clauseCode c++BinarySATRaw.code cs := by
        simpa only [prepend,header_code,List.cons_append,BinarySATRaw.code,frame,List.cons.injEq,true_and] using spelling
      have same:=congrArg (unframe readLiteral) first
      rw [decode_clause,decode_clause,tautology_values] at same
      obtain ⟨hc,tail⟩:=Prod.mk.inj (Option.some.inj same)
      exact ⟨_,tail ▸ BinarySATRaw.parse_code cs,by simp [BinarySATRaw.meaning,←hc]⟩
  · rintro ⟨G,parsed,rfl⟩
    obtain ⟨raw,rfl,rfl⟩:=(BinarySATRaw.parse_iff _ _).mp parsed
    apply (BinarySATRaw.parse_iff _ _).mpr
    exact ⟨tautology k::raw,by simp [prepend,header_code,BinarySATRaw.code,frame],
      by simp [BinarySATRaw.meaning]⟩

theorem sat_prepend (k : ℕ) (x : Word) :
    HistoryCNF.binarySATLanguage (prepend k x)=HistoryCNF.binarySATLanguage x := by
  apply Bool.eq_iff_iff.mpr
  rw [HistoryCNF.binarySATLanguage_correct,HistoryCNF.binarySATLanguage_correct]
  constructor
  · rintro ⟨F,h,a,ok⟩
    obtain ⟨G,parsed,rfl⟩:=(parse_iff _ _ _).mp h
    change (_ && G.eval a)=true at ok
    exact ⟨G,parsed,a,(Bool.and_eq_true_iff.mp ok).2⟩
  · rintro ⟨G,parsed,a,ok⟩
    refine ⟨_,(parse_iff _ _ _).mpr ⟨G,parsed,rfl⟩,a,?_⟩
    change (CNF.Clause.eval a [(0,true),(0,false)] && G.eval a) = true
    cases h : a 0 <;> simp [CNF.Clause.eval,ok,h]

end PhysicalPnp.ProjectionPadding
