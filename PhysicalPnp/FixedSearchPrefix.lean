import PhysicalPnp.FixedSearchPrefixMachine
import PhysicalPnp.MachineReduction

/-! One ordinary NP language answers every prefix-extension question for
the raw binary SAT witness mask. The same native decider is available on
all queries if ordinary P equals NP. -/

namespace PhysicalPnp.FixedSearchPrefix

open BinarySATVerifier (accepts)

theorem checked_language (u : Word) : language u = true ↔
    ∃ mask : Word, mask.length ≤ u.length ∧ check u mask = true := by
  cases parsed : parse u with
  | none => simp [language, check, answer, parsed]
  | some z =>
    rcases z with ⟨x,p⟩
    have spelling := (parse_iff u x p).mp parsed
    have fileBound : x.length ≤ u.length := by rw [spelling, encode_length]; omega
    simp only [language, parsed, Option.elim_some, possible_iff, check, answer,
      Bool.and_eq_true, List.isPrefixOf_iff_prefix]
    constructor
    · rintro ⟨mask, len, pre, hit⟩
      exact ⟨mask, len.trans_le fileBound, pre, hit⟩
    · rintro ⟨mask, _, pre, hit⟩
      exact ⟨mask, ((BinarySATMembership.accepts_iff x mask).mp hit).1, pre, hit⟩

theorem inNP : InNP language := by
  refine ⟨verifier, Polynomial.X, clock, ?_, ?_⟩
  · intro u mask small
    exact ⟨check u mask, verifies u mask (by simpa using small)⟩
  · intro u
    rw [checked_language]
    constructor
    · rintro ⟨mask, small, hit⟩
      exact ⟨mask, by simpa using small, hit ▸ verifies u mask small⟩
    · rintro ⟨mask, small, hit⟩
      have bound : mask.length ≤ u.length := by simpa using small
      exact ⟨mask, bound, Control.halt.inj ((verifies u mask bound).symm.trans hit)⟩

theorem inP_of_equal (equality : PEqualsNP) : InP language := (equality _).mpr inNP

/-- One clock in original file length suffices for every prefix queried during a witness search. -/
theorem uniform_queries (equality : PEqualsNP) :
    ∃ (D : Machine) (p : Polynomial ℕ), ∀ x part : Word, part.length ≤ x.length →
      (D.run (D.initial (encode x part) []) (p.eval x.length)).control = .halt (language (encode x part)) := by
  obtain ⟨D, bound, decider⟩ := inP_of_equal equality
  refine ⟨D, bound.comp (3*Polynomial.X+1), ?_⟩
  intro x part small
  apply D.halt_persists _ _ (decider (encode x part))
  rw [Polynomial.eval_comp]
  apply MachineReduction.mono
  simp [encode_length]
  omega

theorem malformed_file (x p : Word) (bad : HistoryCNF.parse x = none) :
    language (encode x p) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨mask, len, _, hit⟩ := (query_iff x p).mp yes
  have rawYes : HistoryCNF.binarySATLanguage x = true := by
    rw [← empty_prefix, query_iff]
    exact ⟨mask,len,by simp,hit⟩
  simp [HistoryCNF.binarySATLanguage,bad] at rawYes

end PhysicalPnp.FixedSearchPrefix
