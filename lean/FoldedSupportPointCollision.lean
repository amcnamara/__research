import Std

/-! Odd projected supports and the probability of independently selecting equal points. -/
namespace FoldedSupportPointCollision

abbrev Bins := List (Nat × Nat)

def total {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: as => f a + total f as

def leftSize : Bins → Nat := total Prod.fst
def rightSize : Bins → Nat := total Prod.snd
def matchingPairs : Bins → Nat := total (fun p => p.1 * p.2)
def sameOdd (bins : Bins) : Bool :=
  bins.all (fun p => p.1 % 2 == p.2 % 2)

private theorem even_of_no_pair (bins : Bins) (agree : sameOdd bins = true)
    (none : matchingPairs bins = 0) : leftSize bins % 2 = 0 := by
  induction bins with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    simp [sameOdd] at agree
    change a*b + matchingPairs ps = 0 at none
    have ab : a*b = 0 := by omega
    have rest : matchingPairs ps = 0 := by omega
    have same : a%2 = b%2 := agree.1
    have tail : sameOdd ps = true := by simpa [sameOdd] using agree.2
    have evenTail := ih tail rest
    change (a + leftSize ps) % 2 = 0
    rcases Nat.mul_eq_zero.mp ab with h | h <;> omega

/-- This charges actual pairs of choices in the supports, including repeated projected bins. -/
theorem matching_pair_of_same_odd (bins : Bins) (odd : leftSize bins % 2 = 1)
    (agree : sameOdd bins = true) : 1 ≤ matchingPairs bins := by
  by_cases none : matchingPairs bins = 0
  · have even := even_of_no_pair bins agree none
    omega
  · omega

/-- `copies` is the number of times each independent pair of point choices occurs after
clearing the common denominator. The two tail indicators keep their own support sizes. -/
theorem one_draw (bins : Bins) (D scale copies : Nat)
    (odd : leftSize bins % 2 = 1)
    (den : scale = (leftSize bins * rightSize bins) * copies) :
    (if sameOdd bins then scale else 0) ≤
      (D*D) * (copies * matchingPairs bins) +
      (if D < leftSize bins then scale else 0) +
      (if D < rightSize bins then scale else 0) := by
  by_cases agree : sameOdd bins = true
  · have hit := matching_pair_of_same_odd bins odd agree
    by_cases hl : D < leftSize bins
    · simp [agree,hl] <;> omega
    · by_cases hr : D < rightSize bins
      · simp [agree,hl,hr]
      · simp only [agree, hl, hr, if_true, if_false, Nat.add_zero]
        have sizes := Nat.mul_le_mul (Nat.le_of_not_gt hl) (Nat.le_of_not_gt hr)
        have one : copies ≤ copies * matchingPairs bins := by
          simpa using Nat.mul_le_mul_left copies hit
        exact den ▸ Nat.le_trans (Nat.mul_le_mul_right copies sizes) (Nat.mul_le_mul_left _ one)
  · simp [agree]

structure Draw where
  bins : Bins
  weight : Nat
  copies : Nat

def mass (w : Draw → Nat) (ds : List Draw) := total (fun d => d.weight * w d) ds

/-- With the independent point reads at a common denominator, this is
P[same odd projection] ≤ D² P[same single point] + P[left tail] + P[right tail].
The list and weights can encode the full pair of independent conditional Fourier draws. -/
theorem weighted_point_decoding (ds : List Draw) (D scale : Nat)
    (odd : ∀ d ∈ ds, leftSize d.bins % 2 = 1)
    (den : ∀ d ∈ ds, scale = (leftSize d.bins * rightSize d.bins) * d.copies) :
    mass (fun d => if sameOdd d.bins then scale else 0) ds ≤
      (D*D) * mass (fun d => d.copies * matchingPairs d.bins) ds +
      mass (fun d => if D < leftSize d.bins then scale else 0) ds +
      mass (fun d => if D < rightSize d.bins then scale else 0) ds := by
  induction ds with
  | nil => simp [mass, total]
  | cons d ds ih =>
    have row := Nat.mul_le_mul_left d.weight
      (one_draw d.bins D scale d.copies (odd d (by simp)) (den d (by simp)))
    have tail := ih (fun v hv => odd v (by simp [hv])) (fun v hv => den v (by simp [hv]))
    simp only [mass, total, Nat.mul_add] at row tail ⊢
    rw [Nat.mul_left_comm d.weight (D*D)] at row
    omega

#print axioms matching_pair_of_same_odd
#print axioms weighted_point_decoding

end FoldedSupportPointCollision
