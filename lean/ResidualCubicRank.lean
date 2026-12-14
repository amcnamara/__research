import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

namespace ResidualCubicRank

open Finset

/-- In a translate with at most 2^r difference values, separate the two
orientations of the unordered pairs using a single bit. -/
theorem sidonCount {V D : Type} [LinearOrder V] (S : Finset V) (T : Finset D)
    (diff : V → V → D)
    (inside : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → diff i j ∈ T)
    (sidon : ∀ i ∈ S, ∀ j ∈ S, ∀ a ∈ S, ∀ b ∈ S, i ≠ j → a ≠ b →
      diff i j = diff a b → (i = a ∧ j = b) ∨ (i = b ∧ j = a))
    (r : ℕ) (bound : T.card ≤ 2^r) :
    S.card*S.card - S.card ≤ 2^r * 2 := by
  let code : V × V → D × Bool := fun x => (diff x.1 x.2, decide (x.1 < x.2))
  have inj : (↑S.offDiag : Set (V × V)).InjOn code := by
    rintro ⟨i,j⟩ hij ⟨a,b⟩ hab same
    obtain ⟨hi,hj,ne⟩ := mem_offDiag.mp hij
    obtain ⟨ha,hb,ne'⟩ := mem_offDiag.mp hab
    rcases sidon i hi j hj a ha b hb ne ne' (congrArg Prod.fst same) with h|h
    · exact Prod.ext h.1 h.2
    · obtain ⟨rfl,rfl⟩ := h
      have order : decide (i < j) = decide (j < i) := congrArg Prod.snd same
      rcases lt_or_gt_of_ne (show i ≠ j from ne) with t|t
      · simp [t,not_lt.mpr t.le] at order
      · simp [t,not_lt.mpr t.le] at order
  have m : ∀ x ∈ S.offDiag, code x ∈ T ×ˢ (univ : Finset Bool) := by
    intro x hx
    obtain ⟨hi,hj,ne⟩ := mem_offDiag.mp hx
    exact mem_product.mpr ⟨inside _ hi _ hj ne, mem_univ _⟩
  have c := card_le_card_of_injOn code m inj
  rw [offDiag_card,card_product] at c
  exact c.trans (Nat.mul_le_mul bound (by decide))

theorem halfRank (n r : ℕ) (h : n*n - n ≤ 2^r * 2) :
    n ≤ 2^(r/2+2) := by
  let v := 2^(r/2+2)
  have power : 2^r * 2 ≤ v*v := by
    dsimp [v]
    rw [← pow_succ, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  by_contra bad
  have nv : v+1 ≤ n := Nat.lt_of_not_ge bad
  have pos : 0 < v := Nat.pow_pos (by decide)
  have strict : v*v < n*(n-1) :=
    (Nat.mul_lt_mul_of_pos_right (show v < n from nv) pos).trans_le
      (Nat.mul_le_mul_left n (by omega))
  rw [Nat.mul_sub, Nat.mul_one] at strict
  exact (Nat.not_lt_of_le (h.trans power)) strict

theorem nextBudget (q Q U w t : ℕ) (prior : w+Q ≤ q) (extra : t ≤ 4*U*q) :
    w+t*U+Q ≤ (1+4*U^2)*q := by
  calc
    _ = w+Q+t*U := by omega
    _ ≤ q+(4*U*q)*U := Nat.add_le_add prior (Nat.mul_le_mul_right U extra)
    _ = _ := by ring

#print axioms sidonCount
#print axioms halfRank
#print axioms nextBudget

end ResidualCubicRank
