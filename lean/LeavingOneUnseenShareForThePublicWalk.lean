import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/- The intended ring is the binary field. The minus signs make the same
   identities true over any commutative ring. One pad per unordered pair
   is addressed at the smaller index. -/
namespace LeavingOneUnseenShareForThePublicWalk

variable {ι R : Type} [LinearOrder ι] [CommRing R]
  (x y X Y : ι → R) (p : ι → ι → R)

def cross (i j : ι) := x i * y j + x j * y i

def gate (i j : ι) :=
  if i < j then p i j
  else if j < i then cross x y j i - p j i
  else x i * y j

def noise (i j : ι) := if i < j then p i j - x i * y j else 0

theorem split (i j : ι) :
    gate x y p i j = x i * y j + noise x y p i j - noise x y p j i := by
  rcases lt_trichotomy i j with h | h | h
  · simp [gate, noise, h, not_lt.mpr h.le]
  · subst j
    simp [gate, noise]
  · simp only [gate, noise, h, not_lt.mpr h.le, if_false, if_true, cross]
    ring

/-- Change the pad at an increasing pair only if the first share is
    hidden. The received value at the second share is then preserved. -/
def move (r : ι) (i j : ι) :=
  if i = r ∧ i < j then p i j + cross X Y i j - cross x y i j else p i j

theorem rollback (r : ι) :
    move X Y x y (move x y X Y p r) r = p := by
  funext i j
  by_cases hij : i = r ∧ i < j
  · obtain ⟨rfl, h⟩ := hij
    simp only [move, h, and_self, if_true]
    ring
  · simp [move, hij]

theorem unchanged (r : ι) (hx : ∀ i, i ≠ r → X i = x i)
    (hy : ∀ i, i ≠ r → Y i = y i) (i : ι) (hi : i ≠ r) (j : ι) :
    gate X Y (move x y X Y p r) i j = gate x y p i j := by
  by_cases h : i < j
  · simp [gate, h, move, hi]
  by_cases k : j < i
  · by_cases hj : j = r
    · subst j
      simp only [gate, h, k, move, and_self, if_false, if_true]
      ring
    · simp [gate, h, k, move, hj, cross, hx i hi, hx j hj, hy i hi, hy j hj]
  · have eq := le_antisymm (le_of_not_gt k) (le_of_not_gt h)
    subst j
    simp [gate, hx i hi, hy i hi]

variable [Fintype ι]

theorem conserved :
    (∑ i, ∑ j, gate x y p i j) = (∑ i, x i)*(∑ i, y i) := by
  simp only [split, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_mul_sum]
  rw [Finset.sum_comm (f := fun i j => noise x y p j i)]
  ring

/-- Knowing all shares but one and the decoded bit determines the last.
    This also protects every XOR prefix of an inspected output. -/
theorem last (r : ι) (v w : ι → R)
    (h : ∀ i, i ≠ r → v i = w i) (e : ∑ i, v i = ∑ i, w i) :
    v = w := by
  have er : ∑ i ∈ Finset.univ.erase r, v i = ∑ i ∈ Finset.univ.erase r, w i :=
    Finset.sum_congr rfl fun i hi => h i (Finset.mem_erase.mp hi).1
  rw [← Finset.sum_erase_add _ v (Finset.mem_univ r),
      ← Finset.sum_erase_add _ w (Finset.mem_univ r), er] at e
  funext i
  by_cases a : i = r
  · subst i
    exact add_left_cancel e
  · exact h i a

#print axioms rollback
#print axioms unchanged
#print axioms conserved
#print axioms last
end LeavingOneUnseenShareForThePublicWalk
