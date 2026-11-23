import PhysicalPnp.GroundReadoutFlow
import PhysicalPnp.SignedGroundMedian
import Std.Sat.CNF.Basic

/-! On an independent-spin device of zero energy, simultaneous OR readouts of
at most three literal ports represent every 3-CNF on the original assignments.
The number of readouts and literal occurrences is charged to observation. -/
namespace PhysicalPnp.GroundReadoutFlow.Ternary

open Std.Sat (CNF)
open SignedCutFlow (Side)

def independent (n : ℕ) : SignedCut.Network (Fin n) (Fin 0) :=
  ⟨Fin.elim0,Fin.elim0,Fin.elim0⟩

def spinEnergy (x : Side n) := SignedGroundMedian.energy (independent n) (fun _=>1) (fun _ _=>0) x

theorem zero (x : Side n) : spinEnergy x=0 := by simp [spinEnergy,SignedGroundMedian.energy]

def Short (F : CNF (Fin n)) := ∀c∈F,c.length≤3

structure Readout (n : ℕ) where
  literals : CNF.Clause (Fin n)
  arity : literals.length≤3

def read (q : Readout n) (x : Side n) := q.literals.eval x

def install (F : CNF (Fin n)) (short : Short F) : List (Readout n) :=
  F.attach.map (fun c=>⟨c.val,short c.val c.property⟩)

def observations (queries : List (Readout n)) (x : Side n) := queries.all (fun q=>read q x)

theorem read_original (F : CNF (Fin n)) (short : Short F) (x : Side n) :
    observations (install F short) x=F.eval x := by
  simp [observations,install,read,CNF.eval,List.all_map,Function.comp_def]

theorem every_assignment (F : CNF (Fin n)) (short : Short F) (x : Side n) :
    spinEnergy x=0 ∧ observations (install F short) x=true ↔ F.eval x=true := by
  rw [zero,read_original]
  simp

theorem feasibility (F : CNF (Fin n)) (short : Short F) :
    (∃x : Side n,spinEnergy x=0 ∧ observations (install F short) x=true) ↔ ∃x : Side n,F.eval x=true :=
  exists_congr (every_assignment F short)

theorem sizes (F : CNF (Fin n)) (short : Short F) :
    (install F short).length=F.length ∧
      ((install F short).map (fun q=>q.literals.length)).sum=(F.map List.length).sum ∧
      (F.map List.length).sum≤3*F.length := by
  refine ⟨by simp [install],by simp [install,List.map_map,Function.comp_def],?_⟩
  induction F with
  | nil => simp
  | cons c cs ih =>
    have h := short c List.mem_cons_self
    have tail := ih (fun d mem=>short d (List.mem_cons_of_mem _ mem))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

end PhysicalPnp.GroundReadoutFlow.Ternary
