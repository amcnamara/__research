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

end PhysicalPnp.VerifierMaskMatchedFlags
