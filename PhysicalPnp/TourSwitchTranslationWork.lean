import PhysicalPnp.TourSwitchTranslation
import PhysicalPnp.TourSwitchBasisData

/-! Indexed work for the residue search. Modular additions, negations,
multiplications and reductions on lane indices cost one arithmetic operation.
Each new history uses one immutable list cell. Looking for an inverse by
trying all lane residues adds a quadratic terminal scan. -/
namespace PhysicalPnp.TourSwitchTranslation

open TourSwitchBasis (Meter)

def pricedEntry (B : Bank s) (c : Layer s) (r : Lane s) : Meter (Option (List Bool)) :=
  match B.get (previous B c false r) with
  | some fs => ⟨some (false::fs),14⟩
  | none => ⟨(B.get (previous B c true r)).map (true::·),25⟩

theorem pricedEntry_value (B : Bank s) (c : Layer s) (r : Lane s) :
    (pricedEntry B c r).value=entry B c r := by
  cases h : B.get (previous B c false r) <;> simp [pricedEntry,entry,h]

theorem pricedEntry_work (B : Bank s) (c : Layer s) (r : Lane s) : (pricedEntry B c r).work ≤ 25 := by
  cases h : B.get (previous B c false r) <;> simp [pricedEntry,h]

def tableReport : List (Layer s) → Meter (Bank s)
  | [] => ⟨table [],6*(s+1)+3⟩
  | c::cs =>
    let old := tableReport cs
    let row := Vector.ofFn (pricedEntry old.value c)
    let B : Bank s := ⟨c.negative ^^ old.value.negative,row.map (·.value)⟩
    let work := (List.ofFn (fun i : Lane s => (row.get i).work)).sum
    ⟨B,old.work+work+12*(s+1)+5⟩

theorem tableReport_value (cs : List (Layer s)) : (tableReport cs).value=table cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    unfold tableReport table
    dsimp only
    rw [ih]
    congr 1
    ext j hj
    simp [Vector.get,pricedEntry_value]

theorem tableReport_work (cs : List (Layer s)) : (tableReport cs).work ≤ 42*(s+1)*(cs.length+1) := by
  induction cs with
  | nil => change 6*(s+1)+3 ≤ 42*(s+1)*(0+1); omega
  | cons c cs ih =>
    let row := Vector.ofFn (pricedEntry (tableReport cs).value c)
    have each (i : Lane s) : (row.get i).work≤25 := by simpa [row,Vector.get] using pricedEntry_work (tableReport cs).value c i
    have total : (List.ofFn (fun i : Lane s => (row.get i).work)).sum ≤ (s+1)*25 := by
      rw [Fin.sum_ofFn]
      simpa [Lane] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => each i)
    change (tableReport cs).work+_+12*(s+1)+5 ≤ _
    simp only [List.length_cons]
    dsimp only [row] at total
    nlinarith

def report (cs : List (Layer s)) : Meter (Option (List Bool)) :=
  let B := tableReport cs
  ⟨answer B.value,B.work+18*(s+2)^2+5⟩

theorem report_value (cs : List (Layer s)) : (report cs).value=solve cs := by simp [report,solve,tableReport_value]

def solveBudget (lanes layers : ℕ) := 42*lanes*(layers+1)+18*(lanes+1)^2+5

theorem report_work (cs : List (Layer s)) : (report cs).work ≤ solveBudget (s+1) cs.length :=
  Nat.add_le_add_right (Nat.add_le_add_right (tableReport_work cs) _) 5

/-- All allocated residue cells and maximum predecessor lookups across the
whole execution. A chosen predecessor history is accessed through its pointer. -/
theorem cells_and_reads (cs : List (Layer s)) :
    (∑ _ : Fin (cs.length+1), Fintype.card (Lane s)) = (cs.length+1)*(s+1) ∧
    (∑ _ : Fin cs.length, ∑ _ : Lane s, Fintype.card Bool) = 2*cs.length*(s+1) := by
  simp [Lane]; ring

end PhysicalPnp.TourSwitchTranslation
