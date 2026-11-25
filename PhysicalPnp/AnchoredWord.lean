import Mathlib.Data.List.Infix
import Mathlib.Tactic

/-! A forbidden Boolean word observed at a specified end position. An end
position counts the number of bits already read, beginning with zero. -/
namespace PhysicalPnp.AnchoredWord

structure Ban where
  stop : ℕ
  pattern : List Bool
  deriving DecidableEq, Repr

def Fits (p : Ban) (w : List Bool) : Prop :=
  p.stop ≤ w.length ∧ p.pattern <:+ w.take p.stop

def Valid (rules : List Ban) (w : List Bool) : Prop :=
  ∀ p ∈ rules, ¬ Fits p w

instance (p : Ban) (w : List Bool) : Decidable (Fits p w) := by
  unfold Fits
  infer_instance

instance (rules : List Ban) (w : List Bool) : Decidable (Valid rules w) := by
  unfold Valid
  infer_instance

theorem valid_append_bit (rules : List Ban) (w : List Bool) (b : Bool) :
    Valid rules (w ++ [b]) ↔ Valid rules w ∧
      ∀ p ∈ rules, p.stop = w.length + 1 → ¬ p.pattern <:+ w ++ [b] := by
  have old (p : Ban) (h : p.stop ≤ w.length) :
      (w ++ [b]).take p.stop = w.take p.stop := List.take_append_of_le_length h
  have atEnd (p : Ban) (h : p.stop = w.length + 1) :
      (w ++ [b]).take p.stop = w ++ [b] := by simp [h]
  constructor
  · intro valid
    constructor
    · intro p mem hit
      exact valid p mem ⟨le_trans hit.1 (by simp), by rw [old p hit.1]; exact hit.2⟩
    · intro p mem h suf
      exact valid p mem ⟨by simp [h], by rw [atEnd p h]; exact suf⟩
  · rintro ⟨previous, last⟩ p mem ⟨due, suf⟩
    by_cases before : p.stop ≤ w.length
    · exact previous p mem ⟨before, by rwa [old p before] at suf⟩
    · have h : p.stop = w.length + 1 := by
        simp only [List.length_append, List.length_singleton] at due
        omega
      exact last p mem h (by rwa [atEnd p h] at suf)

end PhysicalPnp.AnchoredWord
