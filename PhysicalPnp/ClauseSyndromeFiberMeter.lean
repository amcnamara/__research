import PhysicalPnp.ClauseSyndromeFiberWork
import PhysicalPnp.ClauseSyndromeIndependentWork

/-! Instrument each branch of the Gaussian enumerator. Count its actual pivot
updates and each coefficient row lifted to the next coordinate register. -/
namespace PhysicalPnp.ClauseSyndrome.Fiber

open scoped symmDiff

structure Emission (n : ℕ) where
  words : List (Signal n)
  checks : ℕ
  updates : ℕ
  copies : ℕ

def emit (b : Bool) (tested : Bool × ℕ) (next : Unit → Emission n) : Emission (n+1) :=
  if tested.1 then
    let out := next ()
    ⟨out.words.map (prependBit b),out.checks+1,tested.2+out.updates,out.words.length+out.copies⟩
  else ⟨[],1,tested.2,0⟩

def metered : (xs : List (Signal r)) → Signal r → Emission xs.length
  | [],t => ⟨if t=∅ then [∅] else [],0,0,0⟩
  | a::xs,t =>
    let left := emit false (Independent.queryWork xs t) (fun _=>metered xs t)
    let right := emit true (Independent.queryWork xs (a ∆ t)) (fun _=>metered xs (a ∆ t))
    ⟨left.words++right.words,left.checks+right.checks,left.updates+right.updates,left.copies+right.copies⟩

theorem metered_value (xs : List (Signal r)) (t : Signal r) :
    (metered xs t).words=(scan xs t).value ∧ (metered xs t).checks=(scan xs t).calls := by
  induction xs generalizing t with
  | nil => simp [metered,scan]
  | cons a xs ih =>
    have one (b : Bool) (s : Signal r) :
        let side := emit b (Independent.queryWork xs s) (fun _=>metered xs s)
        let raw := branch b (gauss xs s) (fun _=>scan xs s)
        side.words=raw.value ∧ side.checks=raw.calls := by
      cases h : gauss xs s <;> simp [emit,branch,(Independent.query_spec xs s).1,h,(ih s).1,(ih s).2]
    exact ⟨congrArg₂ List.append (one false t).1 (one true (a ∆ t)).1,
      congrArg₂ Nat.add (one false t).2 (one true (a ∆ t)).2⟩

theorem metered_work (xs : List (Signal r)) (t : Signal r) :
    (metered xs t).updates≤xs.length^2*(metered xs t).checks ∧
    (metered xs t).copies≤xs.length*(metered xs t).words.length := by
  induction xs generalizing t with
  | nil => simp [metered]
  | cons a xs ih =>
    let row (b : Bool) (s : Signal r) := emit b (Independent.queryWork xs s) (fun _=>metered xs s)
    have one (b : Bool) (s : Signal r) :
        (row b s).updates ≤ xs.length^2*(row b s).checks ∧
        (row b s).copies ≤ (xs.length+1)*(row b s).words.length := by
      have query := (Independent.query_spec xs s).2.le.trans (reduction_bound xs s)
      have tail := ih s
      cases h : (Independent.queryWork xs s).1 <;>
        simp only [row,emit,h,Bool.false_eq_true,if_false,if_true,List.length_nil,List.length_map,
          Nat.mul_one,Nat.mul_zero,Nat.mul_add,Nat.add_mul,Nat.one_mul]
      · exact ⟨query,le_rfl⟩
      · constructor <;> omega
    have left := one false t
    have right := one true (a ∆ t)
    change (row false t).updates+(row true (a ∆ t)).updates ≤
        (xs.length+1)^2*((row false t).checks+(row true (a ∆ t)).checks) ∧
        (row false t).copies+(row true (a ∆ t)).copies ≤
        (xs.length+1)*((row false t).words++(row true (a ∆ t)).words).length
    constructor
    · refine (Nat.add_le_add left.1 right.1).trans ?_
      rw [←Nat.mul_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
    · simpa [List.length_append,Nat.mul_add] using Nat.add_le_add left.2 right.2

end PhysicalPnp.ClauseSyndrome.Fiber
