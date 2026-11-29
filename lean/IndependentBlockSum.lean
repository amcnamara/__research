import Std
import Std.Internal.Rat

/-!
Finite independent block sums. A choice is a named local state, and every
occurrence in a block's list is counted. The block may depend on parameters
fixed before the sum, such as a shared source assignment and an anchor.
-/

namespace IndependentBlockSum

/-- Enumerate one choice per block in the order the blocks occur. -/
def tuples (choices : β → List α) : List β → List (List α)
  | [] => [[]]
  | b :: bs => (choices b).flatMap fun x => (tuples choices bs).map (x :: ·)

/-- Product of local weights along a tuple. Mismatched lengths have weight zero. -/
def weight (localWeight : β → α → Nat) : List β → List α → Nat
  | [], [] => 1
  | b :: bs, x :: xs => localWeight b x * weight localWeight bs xs
  | _, _ => 0

/-- Product with empty value one. -/
def product : List Nat → Nat
  | [] => 1
  | n :: ns => n * product ns

private theorem sumAppend (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

private theorem sumScale (xs : List α) (f : α → Nat) (k : Nat) :
    (xs.map (fun x => k * f x)).sum = k * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

private theorem sumRows (states : List α) (tails : List (List α))
    (localWeight : β → α → Nat) (b : β) (bs : List β) :
    ((states.flatMap fun x => tails.map (x :: ·)).map (weight localWeight (b :: bs))).sum =
      (states.map (localWeight b)).sum * (tails.map (weight localWeight bs)).sum := by
  induction states with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, sumAppend, ih, List.map_map,
      Function.comp_def, weight, sumScale, List.map_cons, List.sum_cons, Nat.add_mul]

/-- Summing every tuple weight agrees with multiplying the local sums. -/
theorem sumProduct (choices : β → List α) (localWeight : β → α → Nat) (blocks : List β) :
    ((tuples choices blocks).map (weight localWeight blocks)).sum =
      product (blocks.map fun b => ((choices b).map (localWeight b)).sum) := by
  induction blocks with
  | nil => simp [tuples, weight, product]
  | cons b bs ih => simp only [tuples, sumRows, ih, List.map_cons, product]

/-- The same equality as an exact nonnegative rational. In block `b` the
weight of state `x` is `numerator b x / denominator b`. Finite local tables
may always be written with one positive common denominator per block. Both
partition numerators use the product of those denominators. -/
theorem rationalSumProduct (choices : β → List α) (numerator : β → α → Nat)
    (denominator : β → {n : Nat // 0 < n}) (blocks : List β) :
    Std.Internal.mkRat (((tuples choices blocks).map (weight numerator blocks)).sum : Int)
      (product (blocks.map fun b => (denominator b).val)) =
    Std.Internal.mkRat ((product (blocks.map fun b => ((choices b).map (numerator b)).sum)) : Int)
      (product (blocks.map fun b => (denominator b).val)) := by
  rw [sumProduct]

end IndependentBlockSum
