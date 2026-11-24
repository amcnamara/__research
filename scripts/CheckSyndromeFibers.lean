import PhysicalPnp.ClauseSyndromeFiberRaw
import PhysicalPnp.ClauseSyndromeFiberCollision
import PhysicalPnp.ClauseSyndromeFiberStar

/-! Check the Gaussian fiber and matching reader against direct ternary search,
including an unsuccessful first labeling and the original SAT mask format. -/
namespace FiberChecks

open PhysicalPnp ClauseSyndrome Std.Sat

private def verify (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def signals (n : ℕ) : List (Signal n) :=
  (List.finRange n).sublists.map List.toFinset

private def smallBoards : IO (ℕ × ℕ) := do
  let readings := signals 2
  let pairs := readings.flatMap (fun l => readings.map (fun r => (⟨l,r⟩ : Cell 2)))
  let boards := [[]] ++ pairs.map ([·]) ++ pairs.flatMap (fun a => pairs.map (fun b => [a,b]))
  let mut checked := 0
  let mut feasible := 0
  for cs in boards do
    let xs := Independent.basis cs
    let attainable := outputs cs
    for t in readings do
      let scan := Fiber.scan xs t
      let compatible := (signals xs.length).filter (fun u => Independent.mix xs u == t)
      verify (scan.value.length == compatible.length && scan.value.all (· ∈ compatible) &&
        scan.value.Nodup) "Gaussian fiber lost or repeated a coefficient word"
      let out := Fiber.solve cs t
      verify (out.isSome == decide (t∈attainable)) "matching decision disagrees with the legal table"
      if let some ks := out then
        verify (reading cs ks == some t) "the original sensor settings do not give the requested reading"
        feasible := feasible+1
      checked := checked+1
  return (checked,feasible)

private def rawFiles : IO (List ℕ) := do
  let files : List Word := [[],HistoryCNF.serialize ([] : CNF (Fin 0)),
    HistoryCNF.serialize ([[]] : CNF (Fin 0)),HistoryCNF.serialize ([[(0,true)]] : CNF (Fin 1)),
    HistoryCNF.serialize ([[(0,false)]] : CNF (Fin 1))]
  for v in files do
    let out := Fiber.raw v
    verify (out.isSome == HistoryCNF.binarySATLanguage v) "incorrect decision on the original file"
    if let some mask := out then verify (BinarySATVerifier.accepts v mask) "invalid original occurrence mask"
  let mut dims := []
  for w in [1,2,3,4,5,6,7,8] do
    let file := HistoryCNF.serialize ([(List.finRange w).map (fun i=>(i,true))] : CNF (Fin w))
    let some p := SpectralRawFormula.parse file | throw (IO.userError "single clause did not parse")
    let cs := ClauseMatchedPairs.Syndrome.physicalCells p.formula
    let d := Fiber.excess (Independent.basis cs)
    dims := dims ++ [d]
  return dims

def main : IO Unit := do
  let (checked,feasible) ← smallBoards
  let collision := Fiber.decode Fiber.Collision.cells Fiber.Collision.target
  verify (collision.attempts == 2 && collision.found.isSome) "did not recover from a bad parity labeling"
  for n in [0,1,2,3,4,5,6] do
    let cs := Fiber.Star.cells n
    let jobs := Fiber.scan (Independent.basis cs) Finset.univ
    verify (jobs.value.length == 2^n) "wrong number of candidates on a star"
    verify ((Rails.write (Rails.fixed cs false) Finset.univ).isSome) "singleton sites failed on a star"
  let dims ← rawFiles
  verify (dims == List.range 8) "the Gaussian nullities of the eight raw disjunctions changed"
  IO.println s!"Compared {checked} board–target pairs, checked {feasible} positive witnesses and five raw SAT inputs. Single disjunctions of widths 1 through 8 had label nullities {dims}."

end FiberChecks

def main := FiberChecks.main
