import PhysicalPnp.TourSwitchRingAffineWork
import PhysicalPnp.TourSwitchOddRing
import PhysicalPnp.TourSwitchTargetTables

/-! Check the advice-free reader before and after changing vertex numbers,
and check the ordinary target-table writer on valid and malformed inputs. -/
namespace RecoveredRingChecks

open PhysicalPnp

private def ensure (ok : Bool) (why : String) : IO Unit := unless ok do throw (IO.userError why)

private def ring (m : ℕ) (yes scrambled : Bool) : Word :=
  let e:=TourSwitchOddRing.number m
  let swap:=Equiv.swap (0 : Fin (TourSwitchOddRing.size m)) (Fin.last (TourSwitchOddRing.size m-1))
  let chart:=if scrambled then swap.trans e else e
  TourSwitchWord.encode (TourSwitchOddRing.matrix chart (TourSwitchOddRing.base m yes))

def run : IO Unit := do
  for m in [:3] do
    for scrambled in [false,true] do
      for yes in [false,true] do
        let w:=ring m yes scrambled
        let meter:=TourSwitchRingDiscovery.solveReport w
        ensure (meter.value.isSome==yes && meter.work≤20820*(w.length+1)^2) "ring verdict or work mismatch"
        if let some p:=meter.value then ensure (TourSwitchRawBranch.verify w p) "recovered tour failed on input"
  let swap : Vector (Fin 2) 2:=#v[1,0]
  let idRow : Vector (Fin 2) 2:=#v[0,1]
  let invalid : Vector (Fin 2) 2:=#v[0,0]
  for (row,expected) in [(swap,true),(idRow,false),(invalid,false)] do
    let ts : TourSwitchTarget.Images 2 1:=#v[swap,row]
    let w:=TourSwitchTarget.tableWord ts
    let sol:=TourSwitchRawBranch.solve w
    ensure ((TourSwitchWord.decode w).isSome && sol.isSome==expected) "explicit target table gave wrong verdict"
    if let some p:=sol then ensure (TourSwitchRawBranch.verify w p) "target tour failed"
  IO.println "Checked twelve ring decisions under two numberings and three explicit target tables."

end RecoveredRingChecks

def main : IO Unit := RecoveredRingChecks.run
