import PhysicalPnp.ClauseSyndromePortfolioWork

namespace SyndromeComponentChecks

open PhysicalPnp PhysicalPnp.ClauseSyndrome

private def check (b : Bool) (msg : String) : IO Unit :=
  unless b do throw (IO.userError msg)

/-- Each group offers A or B on its first switch, and B or A xor B on its second. -/
private def triads (n : ℕ) : List (Cell (n+n)) :=
  (List.finRange n).flatMap fun i=>
    let a:=i.castAdd n
    let b:=Fin.natAdd n i
    [⟨{a},{b}⟩,⟨{b},{a,b}⟩]

private def checkBoard (cs : List (Cell 2)) (t : Signal 2) : IO Bool := do
  let xs:=Independent.basis cs
  let legal:=outputs (Independent.axisCells cs)
  let expected:=(legal.filter fun u=>Independent.mix xs u=t).card
  let possible:=decide (t∈outputs cs)
  check ((Deficient.explanations cs t)==expected) "Full support count differs from direct enumeration"
  check ((Deficient.restrictions cs)==Deficient.forbidden cs) "Compiled component table differs"
  for result in [Deficient.prunedSolve cs t,(Portfolio.report cs t).value,Portfolio.reduced cs t] do
    check (result.isSome==possible) "Witness existence differs from direct enumeration"
    if let some ks:=result then check (reading cs ks==some t) "Switch tape fails replay"
  return possible

def main : IO Unit := do
  let pool : List (Signal 2):=[∅,{0},{1},{0,1}]
  let cells: List (Cell 2):=[⟨∅,∅⟩,⟨∅,{0}⟩,⟨{0},{1}⟩,⟨{1},{0,1}⟩,⟨{0,1},{0,1}⟩,⟨{0,1},{0}⟩]
  let mut total:=0
  let mut yes:=0
  for a in cells do
    for b in cells do
      for t in pool do
        if ←checkBoard [a,b] t then yes:=yes+1
        total:=total+1
  for n in [1,2,3,4,5] do
    let cs:=triads n
    let xs:=Independent.basis cs
    let bad:=Deficient.effective cs
    check (Fiber.excess xs==n && (Deficient.restrictions cs).length==n && bad.isEmpty)
      "Independent groups have unexpected nullity or shortages"
    let count:=Avoid.countReport xs bad ∅
    check (count.fits==1 && count.value==2^n) "Reduced search used an unexpected number of fits"
    check (Portfolio.method cs==.components) "Expected a component search"
  let first:=triads 1
  check (Deficient.explanations first ∅==1 && Avoid.count (Independent.basis first) (Deficient.effective first) ∅==2)
    "Removing a dependent exclusion must change the zero-target count in the triad"
  let pair : Cell 2:=⟨{0},{1}⟩
  check (Portfolio.method [pair]==.frontier && Portfolio.method [pair,pair]==.fiber)
    "Expected the other two selection branches"
  let f : LocalReferenceSpin.Formula 1:=[[(0,true)]]
  let w:=HistoryCNF.serialize f
  check ((Portfolio.raw w).any (BinarySATVerifier.accepts w)) "Raw witness failed its original verifier"
  check ((Portfolio.raw (HistoryCNF.serialize (f++[[(0,false)]]))).isNone && (Portfolio.raw []).isNone)
    "The raw reader accepted a contradiction or a malformed file"
  IO.println s!"{total} two-switch targets, {yes} with replayed witnesses. All three branch choices exercised."
  IO.println "Five disjoint triads gave 32 relaxed supports in one fit. One triad has one physically assignable zero support."

end SyndromeComponentChecks

def main:=SyndromeComponentChecks.main
