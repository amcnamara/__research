import PhysicalPnp.ClauseSyndromeFiberReader

/-! Two ways to make the same measured vector compete for different cells.
The first Gaussian labeling cannot be placed. The second one can. -/
namespace PhysicalPnp.ClauseSyndrome.Fiber.Collision

open Independent (basis axisCells)

def cells : List (Cell 2) := [⟨{0,1},∅⟩,⟨{0},{1}⟩]

def target : Signal 2 := {0,1}
def crowded : Signal (basis cells).length := {⟨1,by decide +kernel⟩,⟨2,by decide +kernel⟩}
def available : Signal (basis cells).length := {⟨0,by decide +kernel⟩}

private theorem test (xs : List (Signal r)) (t : Signal r) : gauss xs t=decide (t∈span xs) := by
  apply Bool.eq_iff_iff.mpr
  simp [gauss_iff]

theorem candidates : (scan (basis cells) target).value=[crowded,available] := by
  change (scan ([{0,1},{0},{1}] : List (Signal 2)) target).value=_
  simp only [scan,test,branch]
  decide +kernel

theorem first_rejected : (Axis.Work.measure (axisCells cells) crowded).value=none := by
  have no : crowded∉outputs (axisCells cells) := by decide +kernel
  rw [Axis.Work.value]
  cases h : Axis.solve (axisCells cells) crowded with
  | none => rfl
  | some ks =>
    exact (no ((Axis.complete _ (Independent.aligned cells) _).mp (by simp [h]))).elim

theorem two_attempts : (decode cells target).attempts=2 := by
  have yes : available∈outputs (axisCells cells) := by decide +kernel
  obtain ⟨ks,h⟩ := Option.isSome_iff_exists.mp ((Axis.complete _ (Independent.aligned cells) _).mpr yes)
  have miss := (Axis.Work.value (axisCells cells) crowded).symm.trans first_rejected
  simp [decode,candidates,place,Axis.Work.value,miss,h]

end PhysicalPnp.ClauseSyndrome.Fiber.Collision
