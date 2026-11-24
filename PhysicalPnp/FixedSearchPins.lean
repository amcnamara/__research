import PhysicalPnp.SpectralRawFormula

/-! Turn any proposed answers on ordinary binary SAT files into a candidate
assignment, then check it against the original formula. Each question adds
one unit clause to the pins accumulated so far. This uses the public raw
grammar even when variable names on the original input are noncanonical. -/
namespace PhysicalPnp.FixedSearch

open Std.Sat

def pin (F : CNF (Fin d)) (i : Fin d) (b : Bool) : CNF (Fin d) :=
  [(i,b)] :: F

theorem pin_eval (F : CNF (Fin d)) (i : Fin d) (b : Bool) (a : Fin d → Bool) :
    (pin F i b).eval a = true ↔ a i = b ∧ F.eval a = true := by
  simp [pin,CNF.eval,CNF.Clause.eval]

structure Attempt where
  bits : Word
  queries : List Word

/-- Try assigning false; an affirmative answer selects false, and every
other answer selects true. All choices are checked at the end. -/
def choose (ask : Word → Bool) (F : CNF (Fin d)) : List (Fin d) → Attempt
  | [] => ⟨[],[]⟩
  | i::is =>
    let query := HistoryCNF.serialize (pin F i false)
    let bit := !(ask query)
    let later := choose ask (pin F i bit) is
    ⟨bit :: later.bits,query :: later.queries⟩

theorem counts (ask : Word → Bool) (F : CNF (Fin d)) (is : List (Fin d)) :
    (choose ask F is).bits.length = is.length ∧ (choose ask F is).queries.length = is.length := by
  induction is generalizing F with
  | nil => exact ⟨rfl,rfl⟩
  | cons i is ih =>
    simp only [choose,List.length_cons]
    exact ⟨congrArg Nat.succ (ih _).1,congrArg Nat.succ (ih _).2⟩

theorem records_pin (F : CNF (Fin d)) (i : Fin d) (b : Bool) :
    LocalCNF.records (pin F i b) = 2 + LocalCNF.records F := rfl

/-- Bound every query on the actual adaptive path, including its binary
indices, signs and framing, for arbitrary replies. -/
theorem query_bound (ask : Word → Bool) (F : CNF (Fin d)) (is : List (Fin d))
    (x : Word) (issued : x ∈ (choose ask F is).queries) :
    x.length ≤ 1+(2*d.size+3)*(LocalCNF.records F + 2*is.length) := by
  induction is generalizing F with
  | nil => simp [choose] at issued
  | cons i is ih =>
    simp only [choose,List.mem_cons] at issued
    rcases issued with rfl | later
    · apply (HistoryCNF.serialize_length _).trans
      rw [records_pin,List.length_cons]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    · apply (ih _ later).trans
      rw [records_pin,List.length_cons]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

private theorem serialized_yes (F : CNF (Fin d)) :
    HistoryCNF.binarySATLanguage (HistoryCNF.serialize F) = true ↔ ∃ a, F.eval a = true :=
  (HistoryCNF.binarySATLanguage_correct _).trans (HistoryCNF.serialize_sat_iff _)

theorem correct_choices (ask : Word → Bool) (F : CNF (Fin d)) (is : List (Fin d))
    (truth : ∀ x : Word, x.length ≤ 1+(2*d.size+3)*(LocalCNF.records F + 2*is.length) →
      ask x = HistoryCNF.binarySATLanguage x) (sat : ∃ a, F.eval a = true) :
    ∃ a, F.eval a = true ∧ is.map a = (choose ask F is).bits := by
  induction is generalizing F with
  | nil => obtain ⟨a,h⟩ := sat; exact ⟨a,h,rfl⟩
  | cons i is ih =>
    let query := HistoryCNF.serialize (pin F i false)
    let bit := !(ask query)
    have size : query.length ≤ 1+(2*d.size+3)*(LocalCNF.records F+2*(i::is).length) :=
      query_bound ask F (i::is) query (by simp [choose,query])
    have answer : ask query = true ↔ ∃ a, (pin F i false).eval a = true := by
      rw [truth query size]
      exact serialized_yes _
    have next : ∃ a, (pin F i bit).eval a = true := by
      cases h : ask query with
      | true => simpa [bit,h] using answer.mp h
      | false =>
        obtain ⟨a,model⟩ := sat
        have one : a i = true := by
          cases val : a i with
          | true => rfl
          | false =>
            have yes := answer.mpr ⟨a,(pin_eval ..).mpr ⟨val,model⟩⟩
            simp [h] at yes
        exact ⟨a,(pin_eval ..).mpr ⟨by simpa [bit,h] using one,model⟩⟩
    have restTruth : ∀ x : Word,
        x.length ≤ 1+(2*d.size+3)*(LocalCNF.records (pin F i bit)+2*is.length) →
        ask x = HistoryCNF.binarySATLanguage x := by
      intro x bound
      apply truth x
      simpa [records_pin,Nat.mul_succ,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using bound
    obtain ⟨a,model,tail⟩ := ih _ restTruth next
    obtain ⟨fixed,original⟩ := (pin_eval ..).mp model
    exact ⟨a,original,congrArg₂ List.cons fixed tail⟩

def assignment (bits : Word) (i : Fin d) : Bool := bits[i.val]?.getD false

@[simp] theorem assignment_full (a : Fin d → Bool) :
    assignment (List.ofFn a) = a := by
  funext i
  have h : i.val < (List.ofFn a).length := by simp
  simp [assignment,List.getElem?_eq_getElem h]

/-- An untrusted machine supplies guesses. Only the original parsed
formula can certify a result. Malformed raw words yield no witness. -/
def trial (ask : Word → Bool) (x : Word) : Option Word :=
  (SpectralRawFormula.parse x).bind fun p =>
    let attempt := choose ask p.formula (List.finRange p.names.length)
    if p.formula.eval (assignment attempt.bits) then some attempt.bits else none

theorem sound (ask : Word → Bool) {x bits : Word} (found : trial ask x = some bits) :
    ∃ p, SpectralRawFormula.parse x = some p ∧ bits.length = p.names.length ∧
      p.formula.eval (assignment bits) = true := by
  obtain ⟨p,parsed,next⟩ := Option.bind_eq_some_iff.mp found
  dsimp only at next
  split at next
  next ok =>
    cases next
    exact ⟨p,parsed,by simpa using (counts ask p.formula (List.finRange p.names.length)).1,ok⟩
  next => contradiction

def querySize (n : ℕ) := 1+(2*n+3)*(3*n)

theorem input_bound (x : Word) (p : SpectralRawFormula.Packed) (parsed : SpectralRawFormula.parse x = some p) :
    1+(2*p.names.length.size+3)*(LocalCNF.records p.formula + 2*p.names.length) ≤ querySize x.length := by
  obtain ⟨names,_,records⟩ := SpectralRawFormula.parameter_bounds x p parsed
  have size : p.names.length.size ≤ x.length := (Nat.size_le.mpr Nat.lt_two_pow_self).trans names
  unfold querySize
  apply Nat.add_le_add_left
  exact Nat.mul_le_mul (by omega) (by omega)

theorem complete (ask : Word → Bool) (x : Word)
    (truth : ∀ y : Word, y.length ≤ querySize x.length → ask y = HistoryCNF.binarySATLanguage y)
    (sat : HistoryCNF.BinarySAT x) : (trial ask x).isSome = true := by
  obtain ⟨p,parsed,model⟩ := (SpectralRawFormula.parse_sat x).mp sat
  have enough := input_bound x p parsed
  obtain ⟨a,good,bits⟩ := correct_choices ask p.formula (List.finRange p.names.length)
    (fun y h => truth y (h.trans (by simpa using enough))) model
  rw [← List.ofFn_eq_map] at bits
  simp [trial,parsed,←bits,good]

end PhysicalPnp.FixedSearch
