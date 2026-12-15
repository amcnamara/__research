import Mathlib.Tactic

/- The phase tests share one common price path. No division into runs. -/
namespace OneTrajectoryManyPhaseTests
open Finset

variable {a b q : ℕ → ℝ} {n : ℕ} {E : ℝ}

def Admissible (p q : ℕ → ℝ) (n : ℕ) : Prop :=
  p 0 = 4 ∧ p n = 0 ∧ ∀ i < n, p i - p (i+1) ≤ 2*(q (i+1)-q i)

theorem to_boundary (ha : Admissible a q n)
    (start : q 0 = 0) (total : q n ≤ 2+E) {j : ℕ} (hj : j ≤ n) :
    4 ≤ a j+2*q j ∧ a j+2*q j ≤ 4+2*E := by
  obtain ⟨ini,fin,step⟩ := ha
  have grow (i j : ℕ) (h : i ≤ j) (hl : j ≤ n) :
      a i+2*q i ≤ a j+2*q j := by
    induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      have t : j < n := hl
      linarith only [ih t.le,step _ t]
  constructor
  · linarith only [grow 0 j (Nat.zero_le _) hj,ini,start]
  · linarith only [grow j n hj le_rfl,fin,total]

theorem observed (ha : Admissible a q n) (hb : Admissible b q n)
    (start : q 0 = 0) (total : q n ≤ 2+E) {j : ℕ} (hj : j ≤ n)
    (x y d : ℝ) (hx : |x-a j| ≤ d) (hy : |y-b j| ≤ d) :
    |x-y| ≤ 2*E+2*d := by
  rw [abs_le] at hx hy ⊢
  obtain ⟨al,ah⟩ := to_boundary ha start total hj
  obtain ⟨bl,bh⟩ := to_boundary hb start total hj
  constructor <;> linarith

theorem variation (ha : Admissible a q n) (hb : Admissible b q n)
    (start : q 0 = 0) (total : q n ≤ 2+E) :
    ∑ j ∈ range n, |(a (j+1)-b (j+1))-(a j-b j)| ≤ 4*E := by
  let f (i : ℕ) := a i+b i+4*q i
  obtain ⟨a0,an,sa⟩ := ha
  obtain ⟨b0,bn,sb⟩ := hb
  calc
    _ ≤ ∑ j ∈ range n, (f (j+1)-f j) := by
      refine sum_le_sum fun j hj => ?_
      dsimp [f]
      have h := mem_range.mp hj
      rw [abs_le]
      constructor <;> linarith only [sa j h,sb j h]
    _ = f n-f 0 := sum_range_sub f n
    _ ≤ _ := by dsimp [f]; linarith

end OneTrajectoryManyPhaseTests

#print axioms OneTrajectoryManyPhaseTests.to_boundary
#print axioms OneTrajectoryManyPhaseTests.observed
#print axioms OneTrajectoryManyPhaseTests.variation
