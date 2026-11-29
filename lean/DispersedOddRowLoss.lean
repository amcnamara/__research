import Std.Tactic

/-! Ordinary verifier loss after complementing the exterior sites of each complete
component to the better of its two orientations. -/
namespace DispersedOddRowLoss

structure Corner where
  pivot : Bool
  left : Bool
  right : Bool

def failed (x : Corner) := !x.pivot && !x.left && !x.right
def afterFlip (x : Corner) := !x.pivot && x.left && x.right
def evenRow (x : Corner) := !(xor x.pivot (xor x.left x.right))

theorem disjointFailures (xs : List Corner) :
    xs.countP failed + xs.countP afterFlip ≤ xs.countP evenRow := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rcases x with ⟨p,a,b⟩
    cases p <;> cases a <;> cases b <;>
      simp [List.countP_cons,failed,afterFlip,evenRow] at * <;> omega

def bestCost (xs : List Corner) := min (xs.countP failed) (xs.countP afterFlip)
def occupied (cap : Nat) := if cap = 0 then 0 else 1

private theorem atComponent (xs : List Corner) (cap : Nat) (bound : xs.countP evenRow ≤ cap) :
    2*bestCost xs ≤ cap ∧ bestCost xs + occupied cap ≤ cap := by
  have h := disjointFailures xs
  have hl := Nat.min_le_left (xs.countP failed) (xs.countP afterFlip)
  have hr := Nat.min_le_right (xs.countP failed) (xs.countP afterFlip)
  unfold bestCost occupied
  split <;> omega

/-- For a support of size F occupying t components the optimized literal word costs
at most both floor(F/2) and F-t, even when many reserved rows turn out to be odd. -/
theorem dispersedCost (cs : List (List Corner × Nat))
    (bound : ∀ e ∈ cs, e.1.countP evenRow ≤ e.2) :
    2*(cs.map (fun e => bestCost e.1)).sum ≤ (cs.map Prod.snd).sum ∧
    (cs.map (fun e => bestCost e.1)).sum + (cs.map (fun e => occupied e.2)).sum ≤
      (cs.map Prod.snd).sum := by
  induction cs with
  | nil => decide
  | cons e cs ih =>
    have first := atComponent e.1 e.2 (bound e (List.mem_cons_self ..))
    have rest := ih (fun x hx => bound x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    omega

end DispersedOddRowLoss
