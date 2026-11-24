import PhysicalPnp.TourSwitchClauseReturns
import PhysicalPnp.TourSwitchClauseWord
import PhysicalPnp.TourSwitchClausePreparation
import PhysicalPnp.TourSwitchClauseRareSector

/-! Audit integer return reconstruction by explicit trajectories. An
independent finite-field clock also checks every projector column on the
two nine-site unit-clause controls, with no floating-point tolerance. -/
namespace FrequencyReadoutChecks

open PhysicalPnp PhysicalPnp.TourSwitchClauseRouter Std.Sat

private def ensure (ok : Bool) (why : String) : IO Unit := unless ok do throw (IO.userError why)

private def measured (F : CNF (Fin n)) : IO (Array ℕ) := do
  let s:=slots F
  let d:=D F
  let bank:=build s F
  let mut counts:=Array.replicate (d+1) 0
  for bits in [:2^n] do
    let table:=(successor bank (fun i=>bits.testBit i.val)).toArray.map Fin.val
    for start in [:d] do
      let mut x:=start
      for j in [:d] do
        x:=table[x]!
        if x==start then counts:=counts.modify (j+1) (·+1)
  let data:=Vector.ofFn (fun i : Fin (d+1)=>counts[i.val]!)
  let expected:=(List.range (2^n)).countP (fun bits=>F.eval (fun i=>bits.testBit i.val))
  ensure (readReturns d data==expected) "divisor reconstruction lost a satisfying setting"
  return counts

/-- In F₁₉ the value 4 has order nine and 5 is its inverse. -/
private def window19 (row f : Array ℕ) (t : ℕ) := Id.run do
  let mut out:=Array.replicate row.size 0
  for x in [:row.size] do
    let mut v:=x
    let mut phase:=1
    let mut sum:=0
    for _ in [:t] do
      sum:=(sum+phase*f[v]!)%19
      phase:=(5*phase)%19
      v:=row[v]!
    out:=out.set! x ((sum*((t%19)^17%19))%19)
  return out

private def sweep19 (row : Array ℕ) (f : Array ℕ) :=
  (List.range 9).foldl (fun current j=>window19 row current (9*(j+1))) f

private def filterChecks (F : CNF (Fin 1)) : IO Unit := do
  let mut trace:=0
  let bank:=build (slots F) F
  for b in [false,true] do
    let a:= fun _ : Fin 1=>b
    let row:=(successor bank a).toArray.map Fin.val
    ensure (row.size==9) "finite-field control dimension changed"
    for j in [:row.size] do
      let f:=sweep19 row ((Array.replicate row.size 0).set! j 1)
      ensure (sweep19 row f==f) "time windows failed idempotence"
      for x in [:row.size] do ensure (f[row[x]!]! == (4*f[x]!)%19) "surviving image has wrong phase"
      ensure (f[j]! == if F.eval a then 17 else 0) "incorrect basis projection"
      trace:=(trace+f[j]!)%19
  ensure (trace==([false,true].countP (fun b=>F.eval (fun _=>b)))) "projector trace disagrees with SAT count"

def run : IO Unit := do
  let yes:=twoUnits true
  let no:=twoUnits false
  let positive←measured yes
  let negative←measured no
  ensure (positive.extract 1 5==negative.extract 1 5 && positive != negative) "early or full traces gave wrong comparison"
  for n in [:6] do
    let _←measured (pinned (fun i : Fin n=>i.val%2==1))
  for n in [:5] do
    let y:=RareSector.formula n true
    let z:=RareSector.formula n false
    let py←measured y
    let pz←measured z
    let d:=D y
    ensure ((RareSector.file n true).length==(RareSector.file n false).length &&
      (RareSector.file n true).drop 3==(RareSector.file n false).drop 3) "public sign control changed shape"
    for t in [:d+1] do
      ensure (py[t]!≤pz[t]!+d && pz[t]!≤py[t]!+d) "normalized return contrast exceeds a sector"
    ensure (py[d]! == pz[d]!+(d-slots y)) "trace at the clock period has the wrong contrast"
  filterChecks yes
  filterChecks no
  let packed:=Preparation.prepare (HistoryCNF.serialize yes)
  ensure (packed.value.isSome && packed.work≤400*(11+1)^3) "public bank preparation failed"
  IO.println "Integer traces recover counts on eighteen controls. All 36 nine-site projector columns and five one-sign pairs pass exact arithmetic checks."

end FrequencyReadoutChecks

def main : IO Unit := FrequencyReadoutChecks.run
