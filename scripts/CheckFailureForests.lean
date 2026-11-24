import PhysicalPnp.ClauseFrontierForestSearch
import PhysicalPnp.ClauseFrontierForestControlOrder

/-! Compare public overlap certificates to independent finite sets, including
every restriction of small calibrated universes. Execute the full raw reader
on growing-width files and validate every reported occurrence mask. -/
namespace FailureForestChecks

open PhysicalPnp Std.Sat ClauseFrontierForest

private def ensure (ok : Bool) (msg : String) : IO Unit := unless ok do throw (IO.userError msg)

private def sub (code : ℕ) : Finset (Fin 4) := Finset.univ.filter fun i => code.testBit i.val

private def check_sets : IO Unit := do
  let mut checked := 0
  let mut complete := 0
  let mut strict := 0
  for a in [:16] do
    for b in [:16] do
      for c in [:16] do
        let scopes := [sub a,sub b,sub c]
        let family (j : Fin 3) := scopes[j.val]!
        let ids := List.finRange 3
        let audit := prepare (actual Finset.univ family) ids
        if audit.certified then complete := complete+1
        for pinned in [:16] do
          let U := sub pinned
          let estimated := volume (actual U family) audit.links
          let independent := (U.filter fun x => scopes.any fun s => decide (x ∈ s)).card
          ensure (independent ≤ estimated) "additive accounting underestimated the failure union"
          if audit.certified then ensure (estimated == independent) "a certified cut lost exactness after a pin"
          if independent < estimated then strict := strict+1
          checked := checked+1
  ensure (0 < strict && complete < 16^3) "census missed every imperfect overlap plan"
  IO.println s!"Checked {checked} restricted event families. Of 4096 base plans {complete} were certified. {strict} restricted estimates were strict upper bounds."

private def checkFile (F : CNF (Fin n)) : IO Unit := do
  let count := (List.range (2^n)).countP (fun v => F.eval fun i => v.testBit i.val)
  let p := plan F
  let lb := lower p (ClauseFrontierAffine.constraints F)
  ensure (lb ≤ count) "published lower bound exceeds direct model count"
  if p.certified then ensure (lb == count) "certified count disagrees with truth table"
  let w := HistoryCNF.serialize F
  let found := raw w
  ensure (found.isSome == decide (count>0)) "raw verdict disagrees with truth table"
  if let some v := found then ensure (BinarySATVerifier.accepts w v) "native witness rejected"

private def smallRows : List (CNF.Clause (Fin 6)) :=
  [[(0,true),(1,true),(2,true),(3,true)],[(0,false),(1,false),(2,true),(5,false)],
   [(0,true),(1,true),(4,false),(5,true)],[(0,true),(1,true),(4,true),(5,false)],
   [(0,false),(2,true),(3,true),(4,false)],[(5,false)],[],[(4,true),(4,false)]]

def main : IO Unit := do
  check_sets
  for mask in [:256] do
    let F := smallRows.zipIdx.filterMap fun (r,i) => if mask.testBit i then some r else none
    checkFile F
  for answer in [false,true] do
    checkFile (ClauseFrontierForestControl.formula 0 answer)
  ensure ((raw []).isNone) "malformed file supplied a witness"
  IO.println "Compared 258 original CNFs with truth tables, including both outcomes of the addressed control."

end FailureForestChecks

def main := FailureForestChecks.main
