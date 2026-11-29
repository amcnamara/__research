import Std.Tactic

/-! Exact ordinary loss of the two even rows of a signed three-clause gadget,
and the price of missing dictionary directions when each row has at most two. -/
namespace EvenCornerFiberPrice

def clauseFails (a b c : Bool) : Nat := if a || b || c then 0 else 1

def gateLoss (u v w h : Bool) : Nat :=
  clauseFails u h (xor h u) +
  clauseFails (xor v w) (!(xor h v)) (!(xor h w))

theorem exactPrice (u v w : Bool) :
    min (gateLoss u v w false) (gateLoss u v w true) = clauseFails u v w ∧
    gateLoss u v w (v || w) = clauseFails u v w := by
  cases u <;> cases v <;> cases w <;> decide

def dropped (d : Nat) : Nat := if d = 0 then 0 else 1

private theorem dropPrice (ds : List Nat) (small : ∀ d ∈ ds, d ≤ 2) :
    (ds.map dropped).sum ≤ ds.sum ∧ ds.sum ≤ 2*(ds.map dropped).sum := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    have hd := small d (List.mem_cons_self ..)
    have ht := ih (fun e he => small e (List.mem_cons_of_mem _ he))
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    unfold dropped at *
    split <;> omega

/-- A minimum total axis deficit drops at most twice as many rows as any other basis. -/
theorem twiceBestDeletion (chosen other : List Nat)
    (hc : ∀ d ∈ chosen, d ≤ 2) (ho : ∀ d ∈ other, d ≤ 2)
    (h : chosen.sum ≤ other.sum) :
    (chosen.map dropped).sum ≤ 2*(other.map dropped).sum := by
  have c := dropPrice chosen hc
  have o := dropPrice other ho
  omega

end EvenCornerFiberPrice
