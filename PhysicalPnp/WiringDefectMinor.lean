import PhysicalPnp.WiringBundledMinor
import PhysicalPnp.WiringCrossingDefectFamily

/-! The actual clauses of every crossed six-lane input contain a square
grid minor on both outcomes, for every choice of its local switches. -/
namespace PhysicalPnp.WiringIncidence

open WiringCrossingDefect
open SharingCircle (rot)

def defectSquare (j : ℕ) (switches : Fin (cells j) → Bool) (b : Bool) :
    Rectangle (named (rot (cells j*6)) (copyMap (down j) switches b)) (side j) (side j) := by
  apply groupedRectangle (l:=5) (show side j*side j=cells j from rfl)
  intro r s c neighbor
  let a := rowMajor (show side j*side j=cells j from rfl) (r,c)
  refine ⟨table b (switches a) 0,?_⟩
  change copyMap (down j) switches b (port a 0)=port _ _
  rw [copy_port]
  exact congrArg (fun t => port t _) (south rfl r s c neighbor)

theorem raw_square (j : ℕ) (b : Bool) :
    ∃ F, HistoryCNF.parse (file j b)=some F ∧ Nonempty (Rectangle F (side j) (side j)) :=
  ⟨_,parsed _ _,⟨defectSquare j _ b⟩⟩

end PhysicalPnp.WiringIncidence
