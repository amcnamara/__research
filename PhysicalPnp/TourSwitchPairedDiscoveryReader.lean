import PhysicalPnp.TourSwitchPairedDiscoveryRaw

/-! A raw reader with no hint argument. It spends the discovery budget even
when the proposed order proves unusable. The generic frontier reader validates
the order and the output. Its polynomial bound here uses the intact-graph
promise, while the semantic equivalence and witness verification hold on all
raw words. This ledger charges indexed memory operations. -/
namespace PhysicalPnp.TourSwitchPairedDiscovery

open TourSwitchPaired (Vertex matrix)
open TourSwitchWord (side encode)

def read (w : Word) : TourSwitchBasis.Meter (Option (List ℕ)) :=
  let proposal := report w
  let result := TourSwitchFrontier.reportWith proposal.value w
  ⟨result.value,proposal.steps+result.work+1⟩

theorem read_value (w : Word) : (read w).value = TourSwitchFrontier.solveWith (hint w) w :=
  TourSwitchFrontier.reportWith_value (hint w) w

theorem read_iff (w : Word) : (read w).value.isSome = true ↔
    ∃ v, w.length=v*v ∧ TourSwitchParse.Regular (TourSwitchParse.matrix v w) ∧
      TourSwitchRawBranch.Hamiltonian (TourSwitchParse.matrix v w) := by
  rw [read_value]
  exact TourSwitchFrontier.solveWith_complete _ w

theorem read_verified (w : Word) (out : List ℕ) (hit : (read w).value=some out) :
    TourSwitchRawBranch.verify w out=true := by
  rw [read_value,TourSwitchFrontier.solveWith_eq] at hit
  exact TourSwitchFrontier.candidate_verified _ w out hit

/-- A polynomial cost in raw length L and side v. The stored frontier
vectors have at most 128 entries on this family in any numbering. -/
def budget (L v : ℕ) := TourSwitchRawBranch.sideAllowance L + 9*L + 900*(v+1)^3 + 20 +
  TourSwitchFrontier.rawBound L 128 v + 1

theorem read_work (e : Fin (n+1) ≃ Vertex m) :
    let w := encode (matrix e)
    (read w).work ≤ budget w.length (n+1) := by
  let w := encode (matrix e)
  have sides : side w.length=n+1 := by simp [w]
  have prep := report_steps w
  rw [sides] at prep
  have price := TourSwitchFrontier.reportWith_width (hint w) w 7 (raw_width e)
  change (TourSwitchFrontier.reportWith (hint w) w).work ≤ TourSwitchFrontier.rawBound w.length 128 _ at price
  have hn := hint_length e
  have mono : TourSwitchFrontier.rawBound w.length 128 (TourSwitchFrontier.hintLength (hint w)) ≤
        TourSwitchFrontier.rawBound w.length 128 (n+1) := by
    unfold TourSwitchFrontier.rawBound TourSwitchFrontier.atBudget TourSwitchFrontier.orderCost
    gcongr
  exact Nat.add_le_add_right (Nat.add_le_add prep (price.trans mono)) 1

end PhysicalPnp.TourSwitchPairedDiscovery
