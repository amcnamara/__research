import Mathlib.Tactic

namespace SerialPrismPoolMoves
open Finset

variable {ι : Type*} [DecidableEq ι]

theorem capacity (S T : Finset ι) (C : ι → Finset ι) (D : ℕ)
    (supply : T ⊆ S.biUnion C) (limit : ∀ v ∈ S, (C v).card ≤ D) :
    T.card ≤ D*S.card := by
  calc
    T.card ≤ (S.biUnion C).card := card_le_card supply
    _ ≤ ∑ x ∈ S, (C x).card := card_biUnion_le
    _ ≤ ∑ _ ∈ S, D := sum_le_sum limit
    _ = _ := by simp [mul_comm]

/-- Each usable route vertex has an incoming socket. Two first sites
may be excluded. Every remaining site is kept or touches a kept site. -/
theorem serial (first candidate kept good : Finset ι)
    (socket closed : ι → Finset ι) (a l n : ℕ)
    (size : n = 15+5*l+12*a)
    (route : 4*l+5*a ≤ 4*good.card)
    (starts : first.card ≤ 2)
    (incoming : good ⊆ (first ∪ candidate).biUnion socket)
    (two : ∀ i ∈ first ∪ candidate, (socket i).card ≤ 2)
    (maximal : candidate ⊆ kept.biUnion closed)
    (five : ∀ i ∈ kept, (closed i).card ≤ 5) :
    n ≤ 96*kept.card + 53 := by
  have h := capacity _ _ _ _ incoming two
  have g := capacity _ _ _ _ maximal five
  have u := card_union_le first candidate
  omega

/-- A pair constraint has a fixed true literal, or two distinct true
literals in conflict. Every subset of the chosen changes preserves one. -/
theorem survives (candidate kept changed : Finset ι) (trueSites : Finset ι)
    (edge : ι → ι → Prop)
    (row : (∃ x ∈ trueSites, x ∉ candidate) ∨
      ∃ x ∈ trueSites, ∃ y ∈ trueSites, edge x y)
    (ind : ∀ x ∈ kept, ∀ y ∈ kept, ¬edge x y)
    (sub : kept ⊆ candidate) (used : changed ⊆ kept) :
    ∃ x ∈ trueSites, x ∉ changed := by
  rcases row with ⟨x,hx,away⟩ | ⟨x,hx,y,hy,h⟩
  · exact ⟨x,hx,fun e => away (sub (used e))⟩
  · by_cases e : x ∈ changed
    · exact ⟨y,hy,fun f => ind x (used e) y (used f) h⟩
    · exact ⟨x,hx,e⟩

/-- Starting with a default of weight one and two constant primary words,
the chance of still requiring another core visit after a group of q
solutions is 1/(a+q), irrespective of any other groups. -/
theorem survival (a q : ℕ) (ha : 0 < a) :
    (1/(a:ℚ)) * (1 - (q:ℚ)/(a+q)) = 1/((a:ℚ)+q) := by
  have x : (a:ℚ) ≠ 0 := by positivity
  have y : (a:ℚ)+q ≠ 0 := by positivity
  field_simp

#print axioms serial
#print axioms survives
#print axioms survival

end SerialPrismPoolMoves
