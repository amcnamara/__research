import PhysicalPnp.ClauseSyndromeAvoidWork

namespace SyndromeAvoidChecks

open PhysicalPnp PhysicalPnp.ClauseSyndrome

private def require (b : Bool) (label : String) : IO Unit :=
  unless b do throw (IO.userError label)

private def pass (xs : List (Signal r)) (bad : List (Signal xs.length)) (t : Signal r)
    (u : Signal xs.length) := Independent.mix xs u==t && bad.all (fun s=> !decide (s⊆u))

private def suites : List (List (Signal 3)) := [[],[∅],[{0}],[{0,1},{1,2}],[{1,2},{1,2}]]

def main : IO Unit := do
  let pool : List (Signal 2) := [∅,{0},{1},{0,1}]
  let supports := (List.finRange 3).sublists.map List.toFinset
  let mut cases := 0
  let mut yes := 0
  for a in pool do
    for b in pool do
      for c in pool do
        let xs := [a,b,c]
        for bad in suites do
          for t in pool do
            let count := Avoid.countReport xs bad t
            let slow := (supports.filter (pass xs bad t)).length
            require (count.value==slow && count.fits==2^bad.length) "Affine count or number of fits differed"
            let result := Avoid.report xs bad t
            require (result.value.isSome==(slow>0)) "Different existence verdict"
            if let some u := result.value then
              require (pass xs bad t u) "Returned support failed its public test"
              yes := yes+1
            cases := cases+1
  let labels := ((List.finRange 5).sublists.map List.toFinset).filter (fun s=>s != ∅)
  let bad : List (Signal labels.length) := [Finset.univ]
  let sample := Avoid.countReport labels bad ∅
  require (labels.length==31 && sample.value==2^26-1 && sample.fits==2) "Five-coordinate label census differed"
  IO.println s!"{cases} three-column targets checked; {yes} had verified witnesses."
  IO.println s!"{labels.length} distinct nonzero columns on five coordinates: {sample.value} legal supports from {sample.fits} fits."

end SyndromeAvoidChecks

def main := SyndromeAvoidChecks.main
