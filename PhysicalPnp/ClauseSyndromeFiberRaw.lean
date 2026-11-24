import PhysicalPnp.ClauseSyndromeFiberReader
import PhysicalPnp.ClauseMatchedPairsSyndromeBackend
import PhysicalPnp.DetectorPlacementQuenchWitness

/-! Transfer the label-fiber writer to the original binary file and to the
programmed direction word for a calibrated detector. -/
namespace PhysicalPnp.ClauseSyndrome.Fiber

open ClauseMatchedPairs.Syndrome

def backend : Backend where
  run gs t := solve gs.flatten t
  sound gs t ks := sound gs.flatten t ks
  complete gs t := complete gs.flatten t

def rawWith (plan : Planner) := readUsing backend plan

def raw := rawWith (fun p => defaultPlan p.formula)

theorem checked (v mask : Word) (ok : raw v=some mask) : BinarySATVerifier.accepts v mask=true :=
  using_checked _ _ _ _ ok

theorem raw_complete (v : Word) : (raw v).isSome=true ↔ HistoryCNF.BinarySAT v :=
  using_complete _ _ v

theorem detector (v : Word) :
    1/2 ≤ DetectorPlacement.Quench.launch v (raw v) ↔ HistoryCNF.BinarySAT v :=
  (DetectorPlacement.Quench.launch_iff _ _ (checked v)).trans (raw_complete v)

end PhysicalPnp.ClauseSyndrome.Fiber
