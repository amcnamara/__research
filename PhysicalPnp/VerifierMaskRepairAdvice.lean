import PhysicalPnp.VerifierMaskBoundedRepair

/-! A short classical message suffices to guide one parity elimination to a
compatible private preparation. The decoder reads indices in the current
residual, including distinct indices for repeat occurrences. -/
namespace PhysicalPnp.VerifierMaskRepairAdvice

open Std.Sat VerifierMaskPropagation VerifierMaskBoundedRepair VerifierMaskParityRepair
open private setLiteral from PhysicalPnp.VerifierMaskBoundedRepair
open private lift_model from PhysicalPnp.VerifierMaskPropagation
open private frame unframe readBit unframe_frame framed_bits_length from PhysicalPnp.HistoryCNF

def follow (F : CNF ℕ) : List ℕ → Option (ℕ → Bool)
  | [] => oddModel F
  | i::is => do
    let l ← F.flatten[i]?
    let rest ← follow (residual F l) is
    return setLiteral l rest

theorem follow_sound (is : List ℕ) (F : CNF ℕ) (a : ℕ → Bool) (hit : follow F is=some a) : F.eval a=true := by
  induction is generalizing F a with
  | nil => exact oddModel_sound F a hit
  | cons i is ih =>
    cases found : F.flatten[i]? with
    | none => simp [follow,found] at hit
    | some l =>
      cases rest : follow (residual F l) is with
      | none => simp [follow,found,rest] at hit
      | some u =>
        have same : setLiteral l u=a := by simpa [follow,found,rest] using hit
        exact same ▸ lift_model (ih _ u rest)

/-- Read off exactly the successful branch. Its indices refer to the
current formula, whose occurrence count only decreases. -/
theorem certificate {t : ℕ} {F : CNF ℕ} {a : ℕ → Bool} (found : search t F=some a) :
    ∃ is : List ℕ, is.length≤t ∧ (∀ i∈is, i<literals F) ∧ follow F is=some a := by
  induction t generalizing F a with
  | zero => exact ⟨[],by simp,by simp,found⟩
  | succ t ih =>
    cases start : oddModel F with
    | some u =>
      have eq : u=a := by simpa [search,start] using found
      exact ⟨[],by simp,by simp,by simp [follow,start,eq]⟩
    | none =>
      simp only [search,start] at found
      obtain ⟨l,hL,ok⟩ := List.exists_of_findSome?_eq_some found
      obtain ⟨v,back,rfl⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨is,width,bounds,done⟩ := ih back
      obtain ⟨i,hi,atI⟩ := List.mem_iff_getElem.mp hL
      have here : F.flatten[i]?=some l := (List.getElem?_eq_some_iff).mpr ⟨hi,atI⟩
      have len : F.flatten.length=literals F := by simp [literals,List.length_flatten]
      exact ⟨i::is,by simpa using width,fun j hj => (List.mem_cons.mp hj).elim
        (fun eq => eq ▸ (hi.trans_eq len)) (fun tail => (bounds j tail).trans_le (residual_literals F l)),
        by simp [follow,here,done]⟩

/-- Both lists use the existing public self-delimiting format. This uses
two wire bits per binary digit and has no external length parameter. -/
def encode (is : List ℕ) : Word := frame (fun i : ℕ => BinarySATRaw.digitsCode i.bits) is

private def reader (w : Word) : Option (ℕ × Word) := do
  let (ds,rest) ← unframe readBit w
  return (ds.foldr Nat.bit 0, rest)

def decode (w : Word) : Option (List ℕ) := match unframe reader w with
  | some (is,[]) => some is
  | _ => none

theorem decode_encode (is : List ℕ) : decode (encode is)=some is := by
  have restore (i : ℕ) : i.bits.foldr Nat.bit 0=i := by
    induction i using Nat.binaryRec' with
    | z => simp
    | f b n h ih => simp [Nat.bits_append_bit n b h,ih]
  have ok (i : ℕ) (rest : Word) : reader (BinarySATRaw.digitsCode i.bits++rest)=some (i,rest) := by
    simp [reader,BinarySATRaw.digitsCode,unframe_frame (fun b:Bool=>[b]) readBit (fun _ _=>rfl),restore]
  have file := unframe_frame _ reader ok is []
  simpa [decode,encode,List.append_nil] using congrArg
    (fun s : Option (List ℕ × Word) => match s with | some (js,[]) => some js | _ => none) file

theorem encoded_bound (n : ℕ) (is : List ℕ) (inside : ∀ i∈is,i≤n) :
    (encode is).length ≤ 1+2*(n.size+1)*is.length := by
  induction is with
  | nil => simp [encode,frame]
  | cons i is ih =>
    have width := Nat.size_le_size (inside i (by simp))
    have tail := ih (fun j hj => inside j (List.mem_cons_of_mem _ hj))
    change (true::(BinarySATRaw.digitsCode i.bits++encode is)).length ≤ _
    simp only [List.length_cons,List.length_append,BinarySATRaw.digitsCode,framed_bits_length,Nat.size_eq_bits_len]
    rw [Nat.mul_succ]
    omega

/-- Reject malformed hints and public files. When successful, emit the actual
raw marking of the original file, preserving all noncanonical spellings. -/
def read (x hint : Word) : Option Word := do
  let F ← HistoryCNF.parse x
  let is ← decode hint
  let a ← follow F is
  return VerifierMaskRigidity.fullMask x a

theorem read_sound (x hint w : Word) (hit : read x hint=some w) : BinarySATVerifier.accepts x w=true := by
  cases parsed : HistoryCNF.parse x with
  | none => simp [read,parsed] at hit
  | some F =>
    cases hints : decode hint with
    | none => simp [read,parsed,hints] at hit
    | some is =>
      cases found : follow F is with
      | none => simp [read,parsed,hints,found] at hit
      | some a =>
        have eq : VerifierMaskRigidity.fullMask x a=w := by simpa [read,parsed,hints,found] using hit
        exact eq ▸ VerifierMaskRigidity.fullMask_accepts x F parsed a (follow_sound is F a found)

theorem short_message (x : Word) (t : ℕ) (yes : HistoryCNF.binarySATLanguage x=true)
    (small : Nat.card (VerifierProjectionLine.Fiber x true)<3^(t+1)) :
    ∃ hint w : Word, hint.length ≤ 1+2*(x.length.size+1)*t ∧ read x hint=some w ∧ BinarySATVerifier.accepts x w=true := by
  obtain ⟨F,parsed,v,sat⟩ := (HistoryCNF.binarySATLanguage_correct x).mp yes
  have floor := VerifierMaskRigidity.even_bound x F parsed v sat
  have depth : defects F v≤t := by
    change 3^(defects F v)≤_ at floor
    by_contra! high
    have := Nat.pow_le_pow_right (n:=3) (by decide) high
    omega
  obtain ⟨a,found⟩ := Option.isSome_iff_exists.mp (complete t F v sat depth)
  obtain ⟨is,count,bounds,execution⟩ := certificate found
  have packed : SpectralRawFormula.parse x=some (SpectralRawFormula.pack F) := by simp [SpectralRawFormula.parse,parsed]
  have budget := (SpectralRawFormula.parse_budget _ _ packed).2
  rw [SpectralRawFormula.clause_shape] at budget
  have size : literals F≤x.length := by unfold literals; omega
  have wire := (encoded_bound x.length is (fun i hi => (bounds i hi).le.trans size)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ count) 1)
  have done : read x (encode is)=some (VerifierMaskRigidity.fullMask x a) := by simp [read,parsed,decode_encode,execution]
  exact ⟨_,_,wire,done,read_sound _ _ _ done⟩

end PhysicalPnp.VerifierMaskRepairAdvice
