import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
A hidden pair of public witnesses. The tag locations have pure single-bit
and pairwise-XOR readings. Common locations need not be known.
-/
namespace HiddenWordDifferences

theorem twoReadings (a b t x y z : Bool)
    (first : t ≠ a) (first' : t = b)
    (part : z = x ∨ z = y)
    (pair : (t ^^ z) = (a ^^ x) ∨ (t ^^ z) = (b ^^ y)) : z = y := by
  subst b
  cases t <;> cases a <;> cases x <;> cases y <;> cases z <;> simp_all

/-- The two types of mixed clauses suffice to select the precise pair. -/
theorem onlyTwo {ι : Type*} (a b t : ι → Bool)
    (unit : ∀ i, t i = a i ∨ t i = b i)
    (pair : ∀ i j, i ≠ j →
      (t i ^^ t j) = (a i ^^ a j) ∨ (t i ^^ t j) = (b i ^^ b j)) :
    t = a ∨ t = b := by
  classical
  by_cases eq : ∀ i, t i = a i
  · exact .inl (funext eq)
  obtain ⟨i, hit⟩ := not_forall.mp eq
  have useB := (unit i).resolve_left hit
  right
  funext j
  by_cases same : i = j
  · exact same ▸ useB
  exact twoReadings _ _ _ _ _ _ hit useB (unit j) (pair i j same)

/-- This applies even with arbitrary common and tag-only summands. -/
theorem cancel (x x' a b : Bool) :
    ((x ^^ a) ^^ (x ^^ b)) = ((x' ^^ a) ^^ (x' ^^ b)) := by
  cases x <;> cases x' <;> cases a <;> cases b <;> rfl

variable {Ω C : Type*} [Fintype Ω] [DecidableEq C] [Zero C]

def part (μ : Ω → ℝ) (choose : Ω → C) (χ : Ω → ℝ) (c : C) :=
  ∑ w, if choose w = c then μ w * χ w else 0

/-- If the signed correlation of an adaptively selected parity is
    negative, some nonzero direction has a negative coefficient already.
    The weights include all coins. No independence of choose is needed. -/
theorem negative (μ : Ω → ℝ) (choose : Ω → C) (χ : Ω → ℝ)
    (dirs : Finset C) (ε : ℝ)
    (good : ∀ w, choose w = 0 → 0 ≤ μ w * χ w)
    (all : ∀ w, choose w ≠ 0 → choose w ∈ dirs)
    (nz : (0:C) ∉ dirs)
    (gap : (∑ w, μ w * χ w) < -(dirs.card * ε)) :
    ∃ c, c ≠ 0 ∧ part μ choose χ c < -ε := by
  classical
  have h : ∑ c ∈ dirs, part μ choose χ c ≤ ∑ w, μ w * χ w := by
    unfold part
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro w _
    by_cases hw : choose w = 0
    · simpa [hw, nz] using good w hw
    simp [all w hw]
  by_contra no
  have bound : ∑ _ ∈ dirs, (-ε) ≤ ∑ c ∈ dirs, part μ choose χ c := by
    apply Finset.sum_le_sum
    intro c hc
    exact le_of_not_gt fun bad => no ⟨c, fun ce => nz (ce ▸ hc), bad⟩
  apply (not_le_of_gt gap)
  simpa using bound.trans h

/-- A pivot row, independent before conditioning, has a unique repair. -/
theorem pivot (r s b : Bool) : (s ^^ b = r) ↔ b = (s ^^ r) := by
  cases r <;> cases s <;> cases b <;> decide

#print axioms onlyTwo
#print axioms cancel
#print axioms negative
#print axioms pivot

end HiddenWordDifferences
