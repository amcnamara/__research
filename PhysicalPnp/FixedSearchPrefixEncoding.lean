import PhysicalPnp.BinarySATMembership

/-!
# A fixed query language for extending a binary SAT witness mask

A query spells each prefix bit as a true marker followed by that bit.
A false marker ends the prefix. The remaining bits are the original SAT
file, including its original literal spellings. The candidate witness is
the complete sign-selection mask used by the existing binary verifier.
-/

namespace PhysicalPnp.FixedSearchPrefix

open BinarySATVerifier (accepts)

def encode (x : Word) : Word → Word
  | [] => false :: x
  | b :: p => true :: b :: encode x p

def parse : Word → Option (Word × Word)
  | false :: x => some (x, [])
  | true :: b :: u => (parse u).map (fun z => (z.1, b :: z.2))
  | _ => none

@[simp] theorem parse_encode (x p : Word) : parse (encode x p) = some (x,p) := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [encode, parse, ih]

theorem encode_length (x p : Word) : (encode x p).length = 2*p.length+1+x.length := by
  induction p with
  | nil => simp [encode, Nat.add_comm]
  | cons b p ih => simp [encode, ih]; omega

private theorem parsed_spelling : ∀ (u x p : Word), parse u = some (x,p) → u = encode x p
  | [], _, _, h => by simp [parse] at h
  | [true], _, _, h => by simp [parse] at h
  | false :: t, x, p, h => by
    obtain ⟨rfl, rfl⟩ : t=x ∧ []=p := by simpa [parse] using h
    rfl
  | true :: b :: u, x, p, h => by
    cases eqn : parse u with
    | none => simp [parse, eqn] at h
    | some z =>
      rcases z with ⟨y,rest⟩
      obtain ⟨rfl,rfl⟩ : y=x ∧ b::rest=p := by simpa [parse, eqn] using h
      rw [parsed_spelling u _ _ eqn]
      rfl

theorem parse_iff (u x p : Word) : parse u = some (x,p) ↔ u = encode x p :=
  ⟨parsed_spelling u x p, fun h => h ▸ parse_encode x p⟩

/-- The semantic query is an executable finite search over masks of the original file length. -/
def possible (x p : Word) : Bool := decide (∃ a : Fin x.length → Bool,
  p <+: List.ofFn a ∧ accepts x (List.ofFn a) = true)

def language (u : Word) : Bool := (parse u).elim false (fun z => possible z.1 z.2)

theorem possible_iff (x p : Word) : possible x p = true ↔
    ∃ w : Word, w.length=x.length ∧ p <+: w ∧ accepts x w=true := by
  rw [possible, decide_eq_true_eq]
  constructor
  · rintro ⟨a,pre,hit⟩
    exact ⟨List.ofFn a, List.length_ofFn, pre, hit⟩
  · rintro ⟨w,len,pre,hit⟩
    let a (i : Fin x.length) := w.get (Fin.cast len.symm i)
    have recover : List.ofFn a = w := by
      apply List.ext_getElem
      · simp [len]
      · intro i _ _
        simp [a]
    exact ⟨a, recover ▸ pre, recover ▸ hit⟩

theorem query_iff (x p : Word) : language (encode x p) = true ↔
    ∃ w : Word, w.length=x.length ∧ p <+: w ∧ accepts x w=true := by
  simpa [language] using possible_iff x p

theorem native_query_iff (x p : Word) : language (encode x p) = true ↔
    ∃ w : Word, w.length=x.length ∧ p <+: w ∧
    (BinarySATMembership.verifier.run (BinarySATMembership.verifier.initial x w)
      (BinarySATMembership.clock.eval x.length)).control = .halt true := by
  rw [query_iff]
  apply exists_congr
  intro w
  apply and_congr_right
  intro len
  rw [BinarySATMembership.verifies x w len.le]
  simp

theorem malformed {u : Word} (bad : parse u = none) : language u = false := by simp [language, bad]

theorem empty_prefix (x : Word) : language (encode x []) = HistoryCNF.binarySATLanguage x := by
  apply Bool.eq_iff_iff.mpr
  rw [query_iff, BinarySATGrammar.sat_iff]
  constructor
  · rintro ⟨w,_,_,ok⟩
    exact ⟨w, (BinarySATMembership.accepts_iff x w).mp ok⟩
  · rintro ⟨w,len,valid,consistent⟩
    exact ⟨w,len,by simp,(BinarySATMembership.accepts_iff x w).mpr ⟨len,valid,consistent⟩⟩

theorem too_long (x p : Word) (long : x.length < p.length) : language (encode x p) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨w,len,pre,_⟩ := (query_iff x p).mp yes
  have bound := pre.length_le
  omega

theorem full_prefix (x p : Word) (len : p.length=x.length) :
    language (encode x p) = accepts x p := by
  apply Bool.eq_iff_iff.mpr
  rw [query_iff]
  constructor
  · rintro ⟨w,hw,⟨rest,rfl⟩,hit⟩
    have empty : rest=[] := List.length_eq_zero_iff.mp (by simp at hw; omega)
    simpa [empty] using hit
  · exact fun hit => ⟨p,len,by simp,hit⟩

theorem branch (x p : Word) (short : p.length<x.length) :
    language (encode x p) = (language (encode x (p++[false])) || language (encode x (p++[true]))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, query_iff]
  constructor
  · rintro ⟨w,len,⟨rest,rfl⟩,hit⟩
    cases rest with
    | nil => simp at len; omega
    | cons b rest =>
      have yes : ∃ w : Word, w.length=x.length ∧ (p++[b]) <+: w ∧ accepts x w=true :=
        ⟨_,len,⟨rest,by simp⟩,hit⟩
      cases b
      · exact Or.inl yes
      · exact Or.inr yes
  · have project (b : Bool) : (∃ w : Word, w.length=x.length ∧ (p++[b]) <+: w ∧ accepts x w=true) →
        ∃ w : Word, w.length=x.length ∧ p <+: w ∧ accepts x w=true :=
      fun ⟨w,len,pre,hit⟩ => ⟨w,len,(List.prefix_append p [b]).trans pre,hit⟩
    exact fun yes => yes.elim (project false) (project true)

end PhysicalPnp.FixedSearchPrefix
