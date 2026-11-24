import PhysicalPnp.QuantumSearchDecisionRaw
import PhysicalPnp.QuantumSearchClassical

open PhysicalPnp

private def require (test : Bool) (message : String) : IO Unit :=
  unless test do throw (IO.userError message)

/-- Four entries with amplitude 1/2, reflected about the common uniform vector. -/
private def diffusion : IO Unit := do
  for marked in List.finRange 4 do
    let signed := fun j : Fin 4 => if j=marked then (-1/2:ℚ) else 1/2
    let twiceMean := ((List.ofFn signed).sum)/2
    let result := List.ofFn (fun j=>twiceMean-signed j)
    require (result==List.ofFn (fun j : Fin 4=>if j=marked then (1:ℚ) else 0))
      "A marked suffix failed exact recovery"
  IO.println "One fixed four-address reflection recovered each marked suffix with amplitude one."

private def rawDecision : IO Unit := do
  let w := fun i : Fin 100=>i.val%3==0
  let yes := QuantumSearchDecisionRaw.raw w (w 0)
  let no := QuantumSearchDecisionRaw.raw w (!w 0)
  let flips := ((yes.zip no).zipIdx).filterMap (fun ((a,b),i)=>if a==b then none else some i)
  require (yes.length==1652 && no.length==1652 && flips==[1648]) "Unexpected signed-word geometry"
  require (QuantumSearchDecisionRaw.read yes && !QuantumSearchDecisionRaw.read no) "Native scanner simulation failed"
  let recovered := QuantumSearchClassical.recover (QuantumSearchClassical.leading w)
    (decide (QuantumSearchClassical.ask (QuantumSearchClassical.leading w)=w))
  require (List.ofFn recovered==List.ofFn w) "One classical equality reply failed"
  for first in [false,true] do
    for middle in [false,true] do
      let v : Fin 3→Bool := ![first,middle,!first]
      for last in [false,true] do
        let src := QuantumSearchDecisionRaw.raw v last
        let target := (List.ofFn fun x : Fin 8 =>
          (QuantumSearchDecisionRaw.formula v last).eval (fun j=>x.val.testBit j.val)).count true
        require ((target==1)==QuantumSearchDecisionRaw.read src && (target==if first==last then 1 else 0))
          "A small public verdict disagreed with exhaustive SAT"
  IO.println s!"100 sites, {yes.length} bits per file, flipped offsets {flips}, verdicts yes and no. Eight small files agreed with exhaustive SAT."

def main : IO Unit := do
  diffusion
  rawDecision
