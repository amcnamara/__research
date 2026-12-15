import Std

namespace SlidingResponse

abbrev F := Fin 3

-- The response to the two opposite excitations. These hypotheses follow
-- by summing the consecutive terms in the two directions.
theorem opposite : ∀ x y s : F, y=x+s → x=y+s → x=y := by decide

theorem backStep : ∀ a b c : F, c=b+b-a → b=c → a=b := by decide

-- One k-step recurrence implies the difference identity by subtraction.
-- On a 2k block equal to a reflected recurrence, applying 'opposite'
-- to every interior sum gives the periods below. These alone, together
-- with the difference identity, contradict the initial three values.
theorem noWindow (k t : Nat) (hk : 2 ≤ k) (r : Nat → F)
    (initial : r 0 ≠ r 1 ∨ r 0 ≠ r 2)
    (step : ∀ i, r (i+k+1) = r (i+k) + r (i+k) - r i)
    (both : ∀ i, t ≤ i → i < t+k →
       ∃ s, r (i+k) = r i+s ∧ r i = r (i+k)+s) : False := by
  have period (i : Nat) (hi : t ≤ i) (ht : i < t+k) : r i = r (i+k) := by
    obtain ⟨s,a,b⟩ := both i hi ht
    exact opposite _ _ _ a b
  have change (i : Nat) (hi : t ≤ i) (ht : i+1 < t+k) : r i = r (i+1) := by
    have h := step i
    rw [show i+k+1=i+1+k by omega, ← period (i+1) (by omega) ht,
        ← period i hi (by omega)] at h
    exact Eq.symm (h.trans (show r i+r i-r i = r i from
      (show ∀ a : F, a+a-a=a by decide) _))
  have same (i : Nat) (hi : t ≤ i) (ht : i < t+k) : r i = r t := by
    induction i with
    | zero => have : t = 0 := by omega
              subst t
              rfl
    | succ i ih =>
      by_cases h : i+1=t
      · rw [h]
      · exact (change i (by omega) ht).symm.trans (ih (by omega) (by omega))
  have block (i : Nat) (hi : t ≤ i) (ht : i < t+2*k) : r i = r t := by
    by_cases h : i < t+k
    · exact same i hi h
    · have a := period (i-k) (by omega) (by omega)
      rw [show i-k+k=i by omega] at a
      exact a.symm.trans (same (i-k) (by omega) (by omega))
  have shift (m : Nat) : ∀ i, t ≤ i+m → i < t+2*k → r i = r t := by
    induction m with
    | zero => exact block
    | succ m ih =>
      intro i hi hu
      by_cases h : t ≤ i
      · exact block i h hu
      · have b := ih (i+k) (by omega) (by omega)
        have c := ih (i+k+1) (by omega) (by omega)
        exact (backStep _ _ _ (step i) (b.trans c.symm)).trans b
  have h := shift t
  rcases initial with p|p
  · exact p ((h 0 (by omega) (by omega)).trans (h 1 (by omega) (by omega)).symm)
  · exact p ((h 0 (by omega) (by omega)).trans (h 2 (by omega) (by omega)).symm)

theorem rejoin : ∀ x y s c : F,
    x+y+s=0 → (0-x+c=y+(s+c)) := by decide

theorem translate : ∀ x y s : F, x+(x+y+s)+(y+(x+y+s))+s=0 := by decide

#print axioms noWindow
#print axioms rejoin
#print axioms translate
end SlidingResponse
