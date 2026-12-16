import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-! Finite part of the ordered clock segments argument. A cut inside
an operation can be charged only once there. On intact blocks, the
start and end in each slot mean its local time in the synchronized
forward product, not absolute time in the original computation. -/

namespace FrozenProduct

structure Task (k : ℕ) where
  slot : Fin k
  first : ℕ
  last : ℕ

/-- A damaged block charges the chosen cut and phase (write or compare).
The order assumptions apply only to nondamaged blocks in the same slot. -/
theorem separated {n k : ℕ} (many : k * 2 + k * k < n)
    (split : Fin n → Option (Fin k × Fin 2))
    (unique : ∀ i j d, split i = some d → split j = some d → i = j)
    (w r : Fin n → Task k)
    (rise : ∀ i j, i < j → split i = none → split j = none →
      (w i).slot = (w j).slot → (w i).last < (w j).first)
    (fall : ∀ i j, i < j → split i = none → split j = none →
      (r i).slot = (r j).slot → (r j).last < (r i).first) :
    ∃ i, split i = none ∧
      ((w i).last < (r i).first ∨ (r i).last < (w i).first) := by
  by_contra noneFree
  have conflict (i) (hi : split i = none) :
      (w i).first ≤ (r i).last ∧ (r i).first ≤ (w i).last := by
    exact ⟨Nat.le_of_not_lt (fun h => noneFree ⟨i, hi, Or.inr h⟩),
           Nat.le_of_not_lt (fun h => noneFree ⟨i, hi, Or.inl h⟩)⟩
  let tag (i : Fin n) : (Fin k × Fin 2) ⊕ (Fin k × Fin k) :=
    match split i with
    | some d => .inl d
    | none => .inr ((w i).slot, (r i).slot)
  have ordered (i j) (h : i < j) (he : tag i = tag j) : False := by
    cases hi : split i <;> cases hj : split j <;> simp [tag, hi, hj] at he
    · have l := rise i j h hi hj he.1
      have u := fall i j h hi hj he.2
      have left := conflict i hi
      have right := conflict j hj
      omega
    · exact (ne_of_lt h) (unique i j _ hi (hj.trans (congrArg some he.symm)))
  have one : Function.Injective tag := by
    intro i j he
    rcases lt_trichotomy i j with h|h|h
    · exact (ordered i j h he).elim
    · exact h
    · exact (ordered j i h he.symm).elim
  have small := Fintype.card_le_of_injective tag one
  exact (Nat.not_le_of_lt many) (by simpa using small)

variable {S : Type} {step : S → S → Prop}

theorem progress {safe : S → Prop} (preserved : ∀ x y, safe x → step x y → safe y)
    {first last : ℕ} (p : ℕ → S) (order : first ≤ last)
    (start : safe (p first))
    (run : ∀ i, first ≤ i → i < last → step (p i) (p (i+1))) :
    safe (p last) := by
  induction last with
  | zero =>
    obtain rfl : first = 0 := by omega
    exact start
  | succ last ih =>
    by_cases h : first = last + 1
    · rw [← h]; exact start
    · have ord : first ≤ last := by omega
      exact preserved _ _ (ih ord (by intros; apply run <;> omega))
        (run last ord (by omega))

/-- The middle segment can be empty. The two one-way implications are
supplied by exchanging loops in the spatial automaton, not by assuming
that the altered transition itself was a physical machine operation. -/
theorem twoChanges {safe : S → Prop} (preserved : ∀ x y, safe x → step x y → safe y)
    {i j t : ℕ} (ij : i ≤ j) (jt : j ≤ t) (p q r : ℕ → S)
    (init : safe (p 0))
    (before : ∀ a, 0 ≤ a → a < i → step (p a) (p (a+1)))
    (first : safe (p i) → safe (q i))
    (during : ∀ a, i ≤ a → a < j → step (q a) (q (a+1)))
    (second : safe (q j) → safe (r j))
    (later : ∀ a, j ≤ a → a < t → step (r a) (r (a+1)))
    (refuse : ¬ safe (r t)) : False := by
  have left := first (progress preserved p (Nat.zero_le i) init before)
  have right := second (progress preserved q ij left during)
  exact refuse (progress preserved r jt right later)

#print axioms separated
#print axioms twoChanges
end FrozenProduct
