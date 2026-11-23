import PhysicalPnp.ClauseViolationMomentsPins
import PhysicalPnp.EqualityChainCutEnergy

/-! Exact unnormalized moments of the number of false clauses, restricted by
arbitrary Boolean pins. Expand the power over ordered clause occurrences and
count the assignments making each tuple simultaneously false. -/
namespace PhysicalPnp.ClauseViolationMoments

open LocalReferenceSpin (Formula)
open Std.Sat

/-- Prepend the requirements for every literal in a clause to be false. The
second component counts the visited literal records. -/
def prepare (pins : Pins n) : CNF.Clause (Fin n) → Pins n × ℕ
  | [] => (pins, 0)
  | p :: c =>
    let next := prepare pins c
    ((p.1,!p.2) :: next.1, next.2+1)

theorem prepare_scans (pins : Pins n) (c : CNF.Clause (Fin n)) :
    (prepare pins c).2 = c.length := by induction c <;> simp [prepare, *]

theorem prepare_length (pins : Pins n) (c : CNF.Clause (Fin n)) :
    (prepare pins c).1.length = pins.length + c.length := by
  induction c <;> simp [prepare, *, Nat.add_assoc]

theorem extends_prepare (pins : Pins n) (c : CNF.Clause (Fin n)) (x : Fin n → Bool) :
    Extends (prepare pins c).1 x ↔ c.eval x = false ∧ Extends pins x := by
  induction c with
  | nil => simp [prepare]
  | cons p c ih =>
    rw [prepare,extends_cons,ih,CNF.Clause.eval_cons]
    cases v : x p.1 <;> cases b : p.2 <;> simp [v,b]

structure Report where
  value : ℕ
  visits : ℕ
  scans : ℕ
  deriving Repr

/-- One inspection per branch record, in addition to the recursive work. -/
def collect (branch : α → Report) : List α → Report
  | [] => ⟨0, 0, 0⟩
  | c :: cs =>
    let next := branch c
    let rest := collect branch cs
    ⟨next.value+rest.value, next.visits+rest.visits, next.scans+rest.scans+1⟩

theorem collect_value (branch : α → Report) (cs : List α) :
    (collect branch cs).value = (cs.map (fun c => (branch c).value)).sum := by
  induction cs <;> simp [collect, *]

theorem collect_visits (branch : α → Report) (cs : List α) :
    (collect branch cs).visits = (cs.map (fun c => (branch c).visits)).sum := by
  induction cs <;> simp [collect, *]

theorem collect_scans (branch : α → Report) (cs : List α) :
    (collect branch cs).scans = (cs.map (fun c => (branch c).scans)).sum + cs.length := by
  induction cs <;> simp [collect, *, Nat.add_assoc]

/-- At depth zero the empty tuple contributes the size of the current subcube. -/
def run (F : Formula n) : ℕ → Pins n → Report
  | 0, pins =>
    let s := analyze pins
    ⟨if s.ok then 2^(n-s.distinct) else 0, 1, s.scans⟩
  | k+1, pins =>
    collect (fun c =>
      let sub := prepare pins c
      let child := run F k sub.1
      { child with scans := child.scans + sub.2 }) F

def moment (F : Formula n) (pins : Pins n) (k : ℕ) : ℕ := (run F k pins).value

@[simp] theorem moment_zero (F : Formula n) (pins : Pins n) :
    moment F pins 0 = extensions pins := rfl

theorem moment_succ (F : Formula n) (pins : Pins n) (k : ℕ) :
    moment F pins (k+1) = (F.map (fun c => moment F (prepare pins c).1 k)).sum :=
  collect_value _ _

private theorem sum_swap (cs : List α) [Fintype β] (f : α → β → ℕ) :
    (cs.map (fun c => ∑ x, f c x)).sum = ∑ x, (cs.map (fun c => f c x)).sum := by
  induction cs <;> simp [*,Finset.sum_add_distrib]

private theorem sum_filter (cs : List α) (pred : α → Bool) (v : ℕ) :
    (cs.map (fun c => if pred c then v else 0)).sum = (cs.filter pred).length * v := by
  induction cs with
  | nil => simp
  | cons c cs ih => cases h : pred c <;> simp [h,ih,Nat.succ_mul,Nat.add_comm]

theorem moment_eq (F : Formula n) (pins : Pins n) (k : ℕ) :
    moment F pins k = ∑ x : Fin n → Bool,
      if Extends pins x then (EqualityChainCut.violations F x)^k else 0 := by
  induction k generalizing pins with
  | zero => simpa using extensions_eq pins
  | succ k ih =>
    rw [moment_succ]
    simp_rw [ih]
    rw [sum_swap]
    apply Finset.sum_congr rfl
    intro x _
    simp_rw [extends_prepare]
    by_cases hx : Extends pins x
    · simp only [hx,and_true,if_true]
      have h := sum_filter F (fun c => !c.eval x) ((EqualityChainCut.violations F x)^k)
      simpa only [Bool.not_eq_true', EqualityChainCut.violations, pow_succ'] using h
    · simp [hx]

private theorem sum_const (cs : List α) (v : ℕ) :
    (cs.map (fun _ => v)).sum = cs.length * v := by
  induction cs <;> simp [*,Nat.succ_mul,Nat.add_comm]

/-- Distinct clause positions give distinct tuple visits even for identical clauses. -/
theorem tuple_visits (F : Formula n) (pins : Pins n) (k : ℕ) :
    (run F k pins).visits = F.length^k := by
  induction k generalizing pins with
  | zero => simp [run]
  | succ k ih =>
    simp only [run,collect_visits,ih,sum_const,pow_succ']

end PhysicalPnp.ClauseViolationMoments
