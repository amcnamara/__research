import Std.Tactic

namespace SignedStarPairAudit

/-- At time i, t i counts the remaining true rows and w i the observed
syndrome weight. A flip changes t by at most one and decreases w by d.
The only expansion assumption used here concerns the first possible exit. -/
theorem beforeBarrier (t w : Nat → Nat) (length b d noise : Nat)
    (start : t 0 < b) (budget : w 0 + d*t 0 + noise ≤ 55*b + d*b)
    (sizeStep : ∀ i < length, t (i+1) ≤ t i + 1)
    (weightStep : ∀ i < length, w (i+1) + d ≤ w i)
    (atBarrier : ∀ i ≤ length, t i = b → 55*b < w i + noise) :
    ∀ i ≤ length, t i < b := by
  have potential (i : Nat) (hi : i ≤ length) :
      w i + d*t i ≤ w 0 + d*t 0 := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih =>
      have step := Nat.mul_le_mul_left d (sizeStep i (by omega))
      rw [Nat.mul_succ] at step
      have descent := weightStep i (by omega)
      have previous := ih (by omega)
      omega
  intro i hi
  induction i with
  | zero => exact start
  | succ i ih =>
    have previous := ih (by omega)
    have step := sizeStep i (by omega)
    by_cases atEdge : t (i+1) = b
    · have large := atBarrier (i+1) hi atEdge
      have small := potential (i+1) hi
      rw [atEdge] at small
      omega
    · omega

structure Report where
  target : Bool
  pair : Bool
  first : Bool
  second : Bool

def signScore (target response : Bool) : Int := if target == response then 1 else -1

def shortScore (r : Report) : Int := signScore r.target r.pair
def anchorScore (r : Report) : Int := signScore r.target (xor r.first r.second)
def triangleError (r : Report) : Int := if r.pair == xor r.first r.second then 0 else 1

/-- Replacing each joint report by two evaluations with the same first
address loses at most twice the number of observed triangle failures. -/
theorem anchorBound (rs : List Report) :
    (rs.map shortScore).sum ≤ (rs.map anchorScore).sum + 2*(rs.map triangleError).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have one : shortScore r ≤ anchorScore r + 2*triangleError r := by
      obtain ⟨t,p,a,b⟩ := r
      cases t <;> cases p <;> cases a <;> cases b <;> decide
    simp only [List.map_cons,List.sum_cons] at *
    omega

#print axioms beforeBarrier
#print axioms anchorBound

end SignedStarPairAudit
