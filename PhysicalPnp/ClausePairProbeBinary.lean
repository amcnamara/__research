import PhysicalPnp.GroundReadoutBinarySolverCost
import PhysicalPnp.LocalReferenceSpin

/-! Compile the unary and binary part of a residual CNF to the signed public
2-SAT solver. An empty row emits contradictory unit conditions, using the
tested site. Rows longer than two emit no restriction. -/
namespace PhysicalPnp.ClausePairProbe

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open GroundReadoutBinary (Clause clause holds)

def lower (i : Fin n) : CNF.Clause (Fin n) → List (Clause n)
  | [] => [((i,false),(i,false)),((i,true),(i,true))]
  | [u] => [(u,u)]
  | [u,v] => [(u,v)]
  | _::_::_::_ => []

def system (R : Formula n) (i : Fin n) (b : Bool) : List (Clause n) :=
  ((i,b),(i,b))::R.flatMap (lower i)

theorem lower_iff (i : Fin n) (c : CNF.Clause (Fin n)) (x : Fin n→Bool) :
    holds (lower i c) x ↔ (c.length≤2 → c.eval x=true) := by
  rcases c with _|⟨u,c⟩
  · cases h : x i <;> simp [holds,lower,clause,CNF.Clause.eval,h]
  rcases c with _|⟨v,c⟩
  · simp [holds,lower,clause,CNF.Clause.eval]
  rcases c with _|⟨w,c⟩
  · simp [holds,lower,clause,CNF.Clause.eval]
  · simp [holds,lower]

def Feasible (R : Formula n) (i : Fin n) (b : Bool) (x : Fin n→Bool) :=
  x i=b ∧ ∀ c∈R,c.length≤2 → c.eval x=true

theorem system_iff (R : Formula n) (i : Fin n) (b : Bool) (x : Fin n→Bool) :
    holds (system R i b) x ↔ Feasible R i b x := by
  change (∀q∈((i,b),(i,b))::R.flatMap (lower i),clause q x=true) ↔ _
  rw [List.forall_mem_cons]
  have pin : clause ((i,b),(i,b)) x=true ↔ x i=b := by simp [clause]
  rw [pin]
  refine and_congr_right fun _=>⟨?_,?_⟩
  · intro yes c hc
    exact (lower_iff i c x).mp (fun q mem=>yes q (List.mem_flatMap.mpr ⟨c,hc,mem⟩))
  · intro short q mem
    obtain ⟨c,hc,added⟩ := List.mem_flatMap.mp mem
    exact (lower_iff i c x).mpr (short c hc) q added

private theorem lower_count (i : Fin n) (c : CNF.Clause (Fin n)) : (lower i c).length≤2 := by
  rcases c with _|⟨u,c⟩
  · simp [lower]
  rcases c with _|⟨v,c⟩
  · simp [lower]
  cases c <;> simp [lower]

theorem system_count (R : Formula n) (i : Fin n) (b : Bool) : (system R i b).length≤2*R.length+1 := by
  have h : (R.flatMap (lower i)).length≤2*R.length := by
    induction R with
    | nil => simp
    | cons c R ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      have le := lower_count i c
      omega
  exact Nat.succ_le_succ h

def binaryBudget (n m : ℕ) := 32*(2*m+2)*(n+1)^2+128*(n+1)^3

theorem binary_work (R : Formula n) (i : Fin n) (b : Bool) :
    GroundReadoutBinarySolver.work (system R i b) ≤ binaryBudget n R.length := by
  apply (GroundReadoutBinarySolver.work_bound _).trans
  have limit : (system R i b).length+1 ≤ 2*R.length+2 := by
    have := system_count R i b
    omega
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 limit)) _

end PhysicalPnp.ClausePairProbe
