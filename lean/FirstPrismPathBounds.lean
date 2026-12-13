import Std

namespace FirstPrismPathBounds

-- One assignment of all other paths gives two short lists of bounds.
-- Earlier indices win ties, including repeated constant functions.
def Wins (f : Nat → Int) (n i : Nat) : Prop :=
  i < n ∧ (∀ j, j < n → f j ≤ f i) ∧ (∀ j, j < i → f j < f i)

theorem existsWinner (f : Nat → Int) (n : Nat) (pos : 0 < n) :
    ∃ i, Wins f n i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      refine ⟨0,by omega,?_,fun j hj => by omega⟩
      intro j hj
      have e : j = 0 := by omega
      rw [e]
      omega
    obtain ⟨i,hi,top,first⟩ := ih (by omega)
    by_cases higher : f i < f n
    · refine ⟨n,by omega,?_,?_⟩
      · intro j hj
        by_cases e : j = n
        · rw [e]
          omega
        · have h' := top j (by omega)
          omega
      · intro j hj
        have h' := top j hj
        omega
    · refine ⟨i,by omega,?_,first⟩
      intro j hj
      by_cases e : j = n
      · rw [e]
        omega
      · exact top j (by omega)

theorem uniqueWinner {f : Nat → Int} {n i j : Nat} (a : Wins f n i) (b : Wins f n j) :
    i = j := by
  have u := a.2.1 j b.1
  have v := b.2.1 i a.1
  have p := a.2.2 j
  have q := b.2.2 i
  omega

def pref (w : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => pref w n + w n

theorem interval (w : Nat → Int) (a b t : Nat) :
    pref (fun k => if a ≤ k ∧ k < b then w k else 0) t =
      if a < b then pref w (min b t) - pref w (min a t) else 0 := by
  induction t with
  | zero => simp [pref]
  | succ t ih =>
    rw [pref, ih]
    have h (s : Nat) : pref w (min s (t+1)) =
        pref w (min s t) + (if t < s then w t else 0) := by
      by_cases h' : t < s
      · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega), if_pos h', pref]
      · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega), if_neg h', Int.add_zero]
    rw [h,h]
    repeat' first | omega | split

-- At the unique winning pair the contribution really is the difference of
-- two unaries, even if previous eliminations made the entries negative.
theorem eliminate (w : Nat → Int) (a b : Nat → Nat) (p q i j t : Nat)
    (lo : Wins (fun k => a k) p i) (hi : Wins (fun k => -(b k : Int)) q j)
    (cap : ∀ k, k < q → b k ≤ t) :
    pref (fun x => if (∀ k < p, a k ≤ x) ∧ (∀ k < q, x < b k)
                   then w x else 0) t =
        if a i < b j then pref w (b j) - pref w (a i) else 0 := by
  have cut (x : Nat) :
      ((∀ k < p, a k ≤ x) ∧ (∀ k < q, x < b k)) ↔ a i ≤ x ∧ x < b j := by
    constructor
    · intro h
      exact ⟨h.1 i lo.1, h.2 j hi.1⟩
    · intro h
      constructor
      · intro k hk
        have e : (a k : Int) ≤ a i := lo.2.1 k hk
        omega
      · intro k hk
        have e : -(b k : Int) ≤ -(b j : Int) := hi.2.1 k hk
        omega
  simp only [cut]
  rw [interval, Nat.min_eq_left (cap j hi.1)]
  split
  · have bnd := cap j hi.1
    rw [Nat.min_eq_left (by omega)]
  · rfl

#print axioms existsWinner
#print axioms uniqueWinner
#print axioms interval
#print axioms eliminate
end FirstPrismPathBounds
