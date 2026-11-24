import PhysicalPnp.PairHiddenOptimum
import PhysicalPnp.PairShareBoard

open PhysicalPnp

private def expect (b : Bool) (s : String) : IO Unit := unless b do throw (IO.userError s)

private def compact : IO Unit := do
  let masks := Vector.ofFn (PairHiddenMasks.masks (by decide : 7+100+1≤2^7))
  let index := finSumFinEquiv (m:=7) (n:=100)
  for seed in [0,1] do
    let logical := fun i : Fin 100=>(i.val+seed)%3==0
    let mut rows : Array (Vector Bool 107) := #[]
    for r in List.range 128 do
      let anchor := fun i : Fin 7=>r.testBit i.val
      let x := PairShareDensity.encode masks.get logical anchor
      expect ((List.finRange 100).all fun i=>PairShareDensity.decode masks.get x i==logical i)
        "Seven-anchor decoder lost a logical bit"
      rows := rows.push (Vector.ofFn (fun i=>x (index.symm i)))
    let mut pairs := 0
    for i in List.finRange 107 do
      expect ((rows.filter fun x=>x.get i).size==64) "A physical spin is biased"
      for j in List.finRange 107 do
        if i<j then
          expect ((rows.filter fun x=>x.get i && x.get j).size==32) "A physical pair is correlated"
          pairs := pairs+1
    expect (pairs==5671) "Unexpected number of distinct physical pairs"
    IO.println s!"107 spins, 100-bit word {seed}, 128 exact decodings, {pairs} balanced pairs."
  let three := Vector.ofFn (PairShareDensity.layout (by decide : 100≤Nat.choose 15 2))
  expect (three.toList.eraseDups.length==100 && three.toList.all (fun s=>s.card==2)) "Bad sparse decoder layout"
  IO.println "115-spin systematic layout has 100 distinct two-anchor masks."

def main : IO Unit := compact
