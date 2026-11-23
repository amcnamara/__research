import PhysicalPnp.ClausePairProbeBinary
import PhysicalPnp.ClausePairBlindRestriction

/-! Test each public site with each Boolean value. Absence of a solution of
the restricted binary subsystem excludes that value from every original model.
A candidate of the subsystem is checked against the original signed clauses. -/
namespace PhysicalPnp.ClausePairProbe

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClausePairBlindRestriction (restrict)
open GroundReadoutBinarySolver (solve)

def candidate (F : Formula n) (i : Fin n) (b : Bool) : Option (Vector Bool n) :=
  solve (system (restrict F i b) i b)

def impossible (F : Formula n) (i : Fin n) (b : Bool) := (candidate F i b).isNone

theorem impossible_iff (F : Formula n) (i : Fin n) (b : Bool) :
    impossible F i b=true ↔ ¬∃x,Feasible (restrict F i b) i b x := by
  simp only [impossible,candidate,Option.isNone_iff_eq_none,GroundReadoutBinarySolver.none_iff,system_iff]

private theorem updated (x : Fin n→Bool) (i : Fin n) (b : Bool) (hi : x i=b) :
    Function.update x i b=x := by rw [←hi,Function.update_eq_self]

theorem model_feasible (F : Formula n) (x : Fin n→Bool) (sat : F.eval x=true) (i : Fin n) (b : Bool)
    (hi : x i=b) : Feasible (restrict F i b) i b x := by
  have h : (restrict F i b).eval x=true := by rw [ClausePairBlindRestriction.eval_restrict,updated x i b hi,sat]
  exact ⟨hi,fun c mem _=>List.all_eq_true.mp h c mem⟩

theorem sound (F : Formula n) (i : Fin n) (b : Bool) (blocked : impossible F i b=true) :
    ∀ x,F.eval x=true → x i≠b :=
  fun x sat hi=>(impossible_iff F i b).mp blocked ⟨x,model_feasible F x sat i b hi⟩

theorem complete_binary (F : Formula n) (i : Fin n) (b : Bool)
    (binary : ∀ c∈restrict F i b,c.length≤2) :
    impossible F i b=true ↔ ¬∃x,F.eval x=true ∧ x i=b := by
  refine ⟨fun h ⟨x,sat,bit⟩=>sound F i b h x sat bit,fun excluded=>(impossible_iff ..).mpr ?_⟩
  rintro ⟨x,hi,rows⟩
  have all : (restrict F i b).eval x=true := List.all_eq_true.mpr (fun c mem=>rows c mem (binary c mem))
  rw [ClausePairBlindRestriction.eval_restrict,updated x i b hi] at all
  exact excluded ⟨x,all,hi⟩

/-- Detect an unsatisfiable binary subsystem wherever it occurs in a larger file. -/
theorem subsystem (F G : Formula n) (sub : G⊆F) (i : Fin n) (b : Bool)
    (blocked : impossible G i b=true) : impossible F i b=true := by
  rw [impossible_iff] at blocked ⊢
  rintro ⟨x,hi,rows⟩
  exact blocked ⟨x,hi,fun c mem=>rows c (ClausePairBlindRestriction.subset F G sub i b mem)⟩

/-- A materialized pair of certified exclusions per physical site. -/
def scan (F : Formula n) : Vector (Bool×Bool) n :=
  Vector.ofFn (fun i=>(impossible F i false,impossible F i true))

theorem scan_get (F : Formula n) (i : Fin n) : (scan F).get i=(impossible F i false,impossible F i true) := by
  simp [scan,Vector.get]

def refutes (F : Formula n) :=
  let tested := scan F
  (List.finRange n).any fun i=>let p := tested.get i; p.1 && p.2

theorem refutes_iff (F : Formula n) :
    refutes F=true ↔ ∃i,impossible F i false=true ∧ impossible F i true=true := by simp [refutes,scan_get]

theorem refutes_sound (F : Formula n) (h : refutes F=true) : ¬∃x,F.eval x=true := by
  obtain ⟨i,no,yes⟩ := (refutes_iff F).mp h
  rintro ⟨x,sat⟩
  cases hi : x i with
  | false => exact sound F i false no x sat hi
  | true => exact sound F i true yes x sat hi

/-- A feasible binary word is accepted as a model only if it passes the complete input. -/
def checked (F : Formula n) (i : Fin n) (b : Bool) :=
  (candidate F i b).filter (fun v=>F.eval v.get)

theorem checked_sound (F : Formula n) (i : Fin n) (b : Bool) (v : Vector Bool n) (hit : checked F i b=some v) :
    F.eval v.get=true ∧ v.get i=b := by
  cases result : candidate F i b with
  | none => simp [checked,result] at hit
  | some a =>
    have both : a=v ∧ F.eval v.get=true := by simpa [checked,result] using hit
    obtain ⟨rfl,pass⟩ := both
    have small := (system_iff _ i b a.get).mp (GroundReadoutBinarySolver.sound _ a result)
    exact ⟨pass,small.1⟩

def queries (n : ℕ) := (List.finRange n).flatMap fun i=>[(i,false),(i,true)]

theorem query_count (n : ℕ) : (queries n).length=2*n := by
  simp [queries,List.length_flatMap,Nat.mul_comm]

def findModel (F : Formula n) := (queries n).findSome? (fun p=>checked F p.1 p.2)

theorem find_sound (F : Formula n) (v : Vector Bool n) (hit : findModel F=some v) : F.eval v.get=true := by
  obtain ⟨p,_,found⟩ := List.exists_of_findSome?_eq_some hit
  exact (checked_sound F p.1 p.2 v found).1

end PhysicalPnp.ClausePairProbe
