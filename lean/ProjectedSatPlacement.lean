import PrismSyndromeAnchorFilter

/-! A field point belongs to a bucket of at most its multiplicative order
    in size. All placements on which it is a root lie in one residue
    class. Zero has a singleton bucket. This file checks the resulting
    finite averaging step and both sides of the relative-error test. -/
namespace ProjectedSatPlacement

open PrismSyndromeAnchorFilter

variable {A S : Type}

private theorem scale (xs : List A) (k : Nat) (g : A → Nat) :
    total xs (fun x => k * g x) = k * total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total, Nat.mul_add] at *; exact ih

theorem bucket (xs : List A) (g : A → Nat) (m : Nat)
    (hits : ∀ x ∈ xs, xs.length * g x ≤ xs.length + m) :
    total xs g ≤ xs.length + m := by
  by_cases h : 0 < xs.length
  · have hb := bound xs (fun x => xs.length * g x) (xs.length + m) hits
    rw [scale] at hb
    exact Nat.le_of_mul_le_mul_left hb h
  · have he : xs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [he, total]

private theorem sumAppend (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

theorem allBuckets (bs : List (List A)) (g : A → Nat) (m : Nat)
    (hits : ∀ xs ∈ bs, ∀ x ∈ xs, xs.length * g x ≤ xs.length + m) :
    total bs.flatten g ≤ bs.flatten.length + bs.length * m := by
  induction bs with
  | nil => simp [total]
  | cons xs bs ih =>
    have h := bucket xs g m (hits xs (by simp))
    have h' := ih (fun ys hy => hits ys (by simp [hy]))
    simp only [total, List.flatten_cons, List.map_append, sumAppend,
      List.length_append, List.length_cons, Nat.succ_mul] at *
    omega

theorem slot (bs : List (List A)) (ss : List S) (root : S → A → Bool) (r q s : Nat)
    (hits : ∀ xs ∈ bs, ∀ x ∈ xs, xs.length * (ss.filter (fun j => root j x)).length
                                    ≤ xs.length + ss.length)
    (order : bs.length ≤ 2*s+1) (points : bs.flatten.length = q)
    (power : s*s = q) (size : 4096 ≤ s) (spacing : q = 585*r+1)
    (enough : 1433 ≤ ss.length) :
    ∃ j ∈ ss, (bs.flatten.filter (root j)).length < r := by
  refine findSparse ss (fun j => (bs.flatten.filter (root j)).length) r ?_
  rw [swap]
  apply Nat.lt_of_le_of_lt (allBuckets bs _ ss.length hits)
  have a := Nat.mul_le_mul_right s size
  have b : 2 * bs.length < r := by omega
  have c := Nat.mul_le_mul_right ss.length (Nat.le_of_lt b)
  have d := Nat.mul_le_mul_right r enough
  rw [Nat.mul_assoc, Nat.mul_comm r ss.length] at c
  omega

theorem defaultCost (q r z : Nat) (size : 1 < q) (spacing : q = 585*r+1)
    (few : z ≤ r) :
    123 * 400 * (q*q) < 500 * 99 * ((q-z)*(q-z)) := by
  have h : 584*q ≤ 585*(q-z) := by omega
  have m := Nat.mul_le_mul h h
  rw [Nat.mul_mul_mul_comm 584, Nat.mul_mul_mul_comm 585] at m
  have p := Nat.mul_pos (show 0 < q by omega) (show 0 < q by omega)
  omega

theorem alternativeCost (q r z : Nat) (size : 1 < q) (spacing : q = 585*r+1)
    (many : 8*r ≤ z) :
    500 * 101 * ((q-z)*(q-z)) < 123 * 400 * (q*q) := by
  have h : 586*(q-z) ≤ 578*q := by omega
  have m := Nat.mul_le_mul h h
  rw [Nat.mul_mul_mul_comm 586, Nat.mul_mul_mul_comm 578] at m
  have p := Nat.mul_pos (show 0 < q by omega) (show 0 < q by omega)
  omega

#print axioms slot
#print axioms defaultCost
#print axioms alternativeCost

end ProjectedSatPlacement
