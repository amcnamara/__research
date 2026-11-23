import PhysicalPnp.GroundReadoutFlowDecision
import PhysicalPnp.GroundReadoutBinarySolverCost
import PhysicalPnp.SignedCutFlowCover

/-! Count the verified flow work and binary table work, the two residual-direction
probes per arc, the four queried truth-table entries per readout, and the emitted
clause records. These are numbered finite-table operations. -/
namespace PhysicalPnp.GroundReadoutFlow

open SignedCutFlow (Digraph solve flowWork flowBound source sink)

def work (G : Digraph n m) (s t : Fin n) (goals : List (Readout n)) :=
  let cs := program G s t goals
  flowWork (solve G s t)+2*m+4*goals.length+cs.length+GroundReadoutBinarySolver.work cs

def workCap (n m r : ℕ) :=
  let L := m+2+4*r
  flowBound n m+2*m+4*r+L + (32*(L+1)*(n+1)^2 + 128*(n+1)^3)

theorem work_le (G : Digraph n m) (s t : Fin n) (ne : s≠t) (goals : List (Readout n)) :
    work G s t goals≤workCap n m goals.length := by
  have cut := SignedCutFlow.flow_work_bound G s t ne
  have size := program_length G s t goals
  have sat := GroundReadoutBinarySolver.work_bound (program G s t goals)
  unfold work workCap
  apply Nat.add_le_add
  · gcongr
  · apply sat.trans
    gcongr

theorem ising_work_le (G : SignedCutFlow.Signed n m) (unary : Unary n k) (goals : List (Readout n)) :
    work (attractiveGraph G unary) (source n) (sink n) (goals.map onFree)≤workCap (n+2) (2*(m+k)) goals.length := by
  simpa only [List.length_map,Nat.mul_comm (m+k) 2] using
    work_le (attractiveGraph G unary) (source n) (sink n) (SignedCutFlow.terminals_ne n) (goals.map onFree)

end PhysicalPnp.GroundReadoutFlow
