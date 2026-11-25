import PhysicalPnp.WiringSATTriplesInteger
import PhysicalPnp.WiringTripleRoutingInteger
import PhysicalPnp.WiringSingleRailStates
import PhysicalPnp.WiringSingleRailWriter

/-! From every binary SAT word to one fixed cyclic successor and an
explicit copy permutation. An independently computed four-level signed
assignment satisfies every junction on both positive and negative files. -/
namespace PhysicalPnp.SingleRailSAT

open SharingCircle (rot Order)
open WiringSATTriples (board integerSetting)
open WiringTripleRouting (rail copy integerLift)
open WiringSingleRail (copies FourLevels)
open WiringNinePhase (Affine)

def stations (w : Word) := (30*(board w).length)*7

def program (w : Word) : Order (stations w) :=
  let pair := WiringTripleRouting.compile (board w)
  copies pair.1 pair.2

def file (w : Word) : Word := (WiringSingleRail.Writer.emit (rot _) (program w)).value

theorem file_eq (w : Word) : file w=SharingCircle.word (rot _) (program w) :=
  WiringSingleRail.Writer.emit_value _ _

theorem file_iff (w : Word) : HistoryCNF.BinarySAT (file w) ↔ HistoryCNF.BinarySAT w := by
  rw [file_eq]
  exact (WiringSingleRail.file_iff (rail (board w)) (copy (board w))).trans
    ((WiringTripleRouting.word_iff (board w)).trans (WiringSATTriples.board_iff w))

theorem proper (w : Word) (i : Fin (stations w)) :
    i≠rot _ i ∧ rot _ i≠program w i ∧ i≠program w i :=
  WiringSingleRail.proper _ _ (fun j => (WiringTripleRouting.proper (board w) j).2.2.symm) i

theorem station_bound (w : Word) : stations w≤210*(18+2*w.length) := by
  have count := (WiringSATTriples.raw_sizes w).1
  unfold stations
  omega

theorem bit_bound (w : Word) : (file w).length≤1+(2*(4*stations w).size+3)*(39*stations w) := by
  rw [file_eq]
  simpa only [Nat.mul_comm (stations w) 4] using SharingCircle.size (rot _) (program w)

theorem polynomial_size (w : Word) : (file w).length≤
    1+(8*(210*(18+2*w.length))+3)*(39*(210*(18+2*w.length))) := by
  rw [file_eq]
  apply (SharingCircle.polynomial_size (rot _) (program w)).trans
  have h := station_bound w
  gcongr

private def inner (w : Word) := integerLift (board w) (integerSetting w)
private theorem inner_solves (w : Word) : Affine ℤ (rail (board w)) (copy (board w)) (inner w) :=
  WiringTripleRouting.integerLift_rows _ _ (WiringSATTriples.integer_rows w)
private theorem inner_range (w : Word) : FourLevels (inner w) :=
  WiringTripleRouting.integerLift_bounds _ _ (fun i => by
    have h := WiringSATTriples.integer_range w i
    exact ⟨h.1,by omega⟩)

/-- A signed feasible vector is supplied independently of the Boolean answer. -/
def reference (w : Word) := WiringSingleRail.installInt (rail (board w)) (inner w)
def referenceName (w : Word) := WiringSingleRail.onName (rail (board w)) (inner w)

theorem reference_rows (w : Word) : Affine ℤ (rot (stations w)) (program w) (reference w) :=
  WiringSingleRail.affine _ _ _ (inner_solves w)
theorem reference_range (w : Word) : FourLevels (reference w) :=
  WiringSingleRail.four_levels _ _ (inner_range w)

theorem public_reference (w : Word) :
    (∃ G : Std.Sat.CNF ℕ, HistoryCNF.parse (file w)=some G ∧ WiringNinePhase.Raw.Sums G (referenceName w)) ∧
      FourLevels (referenceName w) := by
  rw [file_eq]
  exact ⟨WiringSingleRail.raw_equations _ _ _ (inner_solves w),WiringSingleRail.levels_on_names _ _ (inner_range w)⟩

end PhysicalPnp.SingleRailSAT
