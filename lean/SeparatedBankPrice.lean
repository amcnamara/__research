import Std.Tactic

/-! Count a critical signed row drawn from a shared bank, then bound the change of its
bounded star price after deleting a fixed number of candidates. -/
namespace SeparatedBankPrice

def pairs (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun x => ys.map (fun y => (x, y)))

theorem pairHits (xs : List α) (ys : List β) (left : α → Bool) (right : β → Bool) :
    (pairs xs ys).countP (fun p => left p.1 && right p.2) =
      xs.countP left * ys.countP right := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    change (((ys.map (fun y => (x, y))) ++ pairs xs ys).countP _) = _
    rw [List.countP_append, ih, List.countP_map, List.countP_cons]
    cases h : left x <;> simp [Function.comp_def, h, Nat.succ_mul, Nat.add_comm]

/-- Bank identity is shared by the two exterior names. Their internal positions vary independently. -/
theorem sameBankHits (banks : List (List α × List β)) (left : α → Bool) (right : β → Bool) :
    (banks.flatMap (fun bank => pairs bank.1 bank.2)).countP (fun p => left p.1 && right p.2) =
      (banks.map (fun bank => bank.1.countP left * bank.2.countP right)).sum := by
  induction banks with
  | nil => rfl
  | cons bank banks ih => simp [List.countP_append, pairHits, ih]

/-- The difference between the kept and full empirical means is at most the deleted
fraction times the range. Both inequalities are written with denominators cleared. -/
theorem trimmedPrice (k d kept dropped cap : Nat) (hk : kept ≤ cap*k) (hd : dropped ≤ cap*d) :
    k*(kept+dropped) ≤ (k+d)*kept + k*d*cap ∧
    (k+d)*kept ≤ k*(kept+dropped) + k*d*cap := by
  have low : k*dropped ≤ k*d*cap := by
    calc
      _ ≤ k*(cap*d) := Nat.mul_le_mul_left k hd
      _ = _ := by ac_rfl
  have high : d*kept ≤ k*d*cap := by
    calc
      _ ≤ d*(cap*k) := Nat.mul_le_mul_left d hk
      _ = _ := by ac_rfl
  simp only [Nat.mul_add, Nat.add_mul]
  omega

end SeparatedBankPrice
