import Std

namespace LowRowsAroundOneSwitch

variable {E : Type}

def weight (edges : List E) (f : E → Bool) : Nat :=
  (edges.map fun e => (f e).toNat).sum

theorem xorCount (edges : List E) (z s : E → Bool) :
    weight edges (fun e => z e ^^ s e) + 2 * weight edges (fun e => z e && s e)
    = weight edges z + weight edges s := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    unfold weight at *
    simp only [List.map_cons, List.sum_cons] at *
    cases z e <;> cases s e <;> simp only [Bool.false_xor, Bool.true_xor,
      Bool.false_and, Bool.true_and, Bool.not_true, Bool.not_false,
      Bool.toNat_true, Bool.toNat_false] <;> omega

def charges (edges : List E) (z : E → Bool) (stars : List (E → Bool)) :=
  (stars.map fun s => weight edges (fun e => z e && s e)).sum

theorem lower (edges : List E) (z : E → Bool) (stars : List (E → Bool))
    (low : ∀ s ∈ stars, weight edges (fun e => z e ^^ s e) ≤ weight edges s) :
    stars.length * weight edges z ≤ 2 * charges edges z stars := by
  induction stars with
  | nil => simp
  | cons s ss ih =>
    have first := low s (List.mem_cons_self)
    have tail := ih (fun t h => low t (List.mem_cons_of_mem _ h))
    have hit := xorCount edges z s
    unfold charges at *
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem double (edges : List E) (z : E → Bool) (stars : List (E → Bool))
    (twice : ∀ e, (stars.map fun s => (s e).toNat).sum ≤ 2) :
    charges edges z stars ≤ 2 * weight edges z := by
  induction edges with
  | nil =>
    unfold charges weight
    simp
    clear twice
    induction stars <;> simp_all
  | cons e es ih =>
    have split :
        charges (e :: es) z stars =
        (if z e then (stars.map fun s => (s e).toNat).sum else 0) + charges es z stars := by
      clear twice ih
      induction stars with
      | nil => simp [charges]
      | cons s ss h =>
        unfold charges weight at *
        cases he : z e <;> simp [he] at * <;> omega
    rw [split]
    have cap := twice e
    unfold weight at *
    simp only [List.map_cons, List.sum_cons]
    cases he : z e <;> simp only [he, Bool.toNat_true, Bool.toNat_false,
      Bool.false_eq_true, if_true, if_false] <;> omega

theorem atMostFour (edges : List E) (z : E → Bool) (stars : List (E → Bool))
    (nonzero : 0 < weight edges z)
    (low : ∀ s ∈ stars, weight edges (fun e => z e ^^ s e) ≤ weight edges s)
    (twice : ∀ e, (stars.map fun s => (s e).toNat).sum ≤ 2) :
    stars.length ≤ 4 := by
  have a := lower edges z stars low
  have b := double edges z stars twice
  by_cases h : stars.length ≤ 4
  · exact h
  · have c := Nat.mul_le_mul_right (weight edges z) (show 5 ≤ stars.length by omega)
    omega

#print axioms xorCount
#print axioms lower
#print axioms double
#print axioms atMostFour

end LowRowsAroundOneSwitch
