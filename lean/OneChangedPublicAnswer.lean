import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
After fixing all public information and the external coins, a history
specifies the entire next question. The reply is the first feasible
witness in a fixed order with an always legal last (empty) certificate.
Checking this witness can inspect a different set of rows on every run.
-/
namespace PublicRefresh
open Finset
variable {I W E : Type} [DecidableEq I]

structure Reader (W I : Type) where
  width : ℕ
  answer : W → List ℕ → ℕ
  legal : W → List ℕ → ℕ → Prop
  least : ∀ w h j, legal w h j → answer w h ≤ j
  rows : W → List ℕ → Finset I
  size : ∀ w h, (rows w h).card ≤ width
  cell : W → I → ℕ
  keep : ∀ w w' h, (∀ i ∈ rows w h, cell w i = cell w' i) → legal w' h (answer w h)

namespace Reader

variable (H : Reader W I)

/-- Most recent answer first. -/
def trace (w : W) : ℕ → List ℕ
  | 0 => []
  | n+1 => H.answer w (trace w n) :: trace w n

def spent (w : W) : ℕ → Finset I
  | 0 => ∅
  | n+1 => spent w n ∪ H.rows w (H.trace w n)

theorem budget (w : W) (n : ℕ) : (H.spent w n).card ≤ n * H.width := by
  induction n with
  | zero => simp [spent]
  | succ n ih =>
    rw [spent, Nat.succ_mul]
    exact (card_union_le ..).trans (Nat.add_le_add ih (H.size ..))

theorem synchronize (w w' : W) (n : ℕ)
    (same : ∀ i ∈ H.spent w n, H.cell w i = H.cell w' i)
    (other : ∀ i ∈ H.spent w' n, H.cell w' i = H.cell w i) :
    H.trace w n = H.trace w' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [spent] at same other
    have before := ih (fun i hi => same i (mem_union_left _ hi))
      (fun i hi => other i (mem_union_left _ hi))
    have one := H.keep w w' (H.trace w n) fun i hi => same i (mem_union_right _ hi)
    have two := H.keep w' w (H.trace w' n) fun i hi => other i (mem_union_right _ hi)
    rw [before] at one
    rw [trace, trace, before]
    exact congrArg (· :: H.trace w' n) (Nat.le_antisymm (H.least _ _ _ two) (H.least _ _ _ one))

variable [Fintype E] [DecidableEq E] [Fintype W] [DecidableEq W]

/-- No independence between different rows is required. -/
def Rare (read : E → W) (changed : E → Finset I) (D M : ℕ) : Prop :=
  ∀ w i, D * (univ.filter fun e => read e = w ∧ i ∈ changed e).card ≤
    M * (univ.filter fun e => read e = w).card

def hits (read : E → W) (changed : E → Finset I) (n : ℕ) : Finset E :=
  univ.filter fun e => ∃ i ∈ H.spent (read e) n, i ∈ changed e

theorem one_side (read : E → W) (changed : E → Finset I) (n D M : ℕ)
    (rare : Rare read changed D M) :
    D * (H.hits read changed n).card ≤ n * H.width * M * Fintype.card E := by
  have partition (s : Finset E) : s.card = ∑ w : W, (s.filter fun e => read e = w).card := by
    simpa using (sum_card_fiberwise_eq_card_filter s (univ : Finset W) read).symm
  rw [partition, ← card_univ, partition univ, mul_sum, mul_sum]
  apply sum_le_sum
  intro w _
  let bad := fun i : I => univ.filter fun e => read e = w ∧ i ∈ changed e
  have sub : ((H.hits read changed n).filter fun e => read e = w) ⊆
      (H.spent w n).biUnion bad := by
    intro e he
    obtain ⟨hit, hw⟩ := mem_filter.mp he
    obtain ⟨i, hi, hch⟩ := (mem_filter.mp hit).2
    rw [hw] at hi
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, hw, hch⟩⟩
  refine (Nat.mul_le_mul_left D ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (s := H.spent w n) (fun i _ => rare w i)).trans ?_
  rw [sum_const, Nat.nsmul_eq_mul, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (H.budget w n))

theorem adaptive_disagreement (left right : E → W) (changed : E → Finset I) (n D M : ℕ)
    (rare : Rare left changed D M) (rare' : Rare right changed D M)
    (cover : ∀ e i, i ∉ changed e → H.cell (left e) i = H.cell (right e) i) :
    D * (univ.filter fun e => H.trace (left e) n ≠ H.trace (right e) n).card ≤
      2 * n * H.width * M * Fintype.card E := by
  have sub : (univ.filter fun e => H.trace (left e) n ≠ H.trace (right e) n) ⊆
      H.hits left changed n ∪ H.hits right changed n := by
    intro e he
    by_contra h
    apply (mem_filter.mp he).2
    apply H.synchronize
    · intro i hi
      exact cover e i fun hh => h (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, i, hi, hh⟩))
    · intro i hi
      exact (cover e i fun hh => h (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hh⟩))).symm
  refine (Nat.mul_le_mul_left D ((card_le_card sub).trans (card_union_le ..))).trans ?_
  rw [Nat.mul_add]
  refine (Nat.add_le_add (H.one_side left changed n D M rare)
    (H.one_side right changed n D M rare')).trans ?_
  exact le_of_eq (by ring)

end Reader
end PublicRefresh

#print axioms PublicRefresh.Reader.synchronize
#print axioms PublicRefresh.Reader.adaptive_disagreement
