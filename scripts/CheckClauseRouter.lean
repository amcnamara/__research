import PhysicalPnp.TourSwitchClauseWord
import PhysicalPnp.TourSwitchRawBranchCheck
import PhysicalPnp.TourSwitchClauseStationaryCounts

/-! Independently enumerate numeric successor orbits and compare the
native masks, per-setting orbit count and the plain tour-file writer. -/
namespace ClauseRouterChecks

open PhysicalPnp PhysicalPnp.TourSwitchClauseRouter Std.Sat

private def ensure (check : Bool) (msg : String) : IO Unit := unless check do throw (IO.userError msg)

private def orbitCount (table : Array ℕ) : ℕ := Id.run do
  let mut seen:=Array.replicate table.size false
  let mut count:=0
  for start in [:table.size] do
    if !seen[start]! then
      count:=count+1
      let mut atVertex:=start
      for _ in [:table.size] do
        if atVertex≥table.size || seen[atVertex]! then break
        seen:=seen.set! atVertex true
        atVertex:=table[atVertex]!
  return count

private def audit (w : Word) (expected : Bool) : IO ℕ := do
  ensure (language w==expected) "word decision disagrees with direct truth table"
  let found:=recover w
  ensure (found.isSome==expected) "mask existence mismatch"
  if let some mask:=found then
    ensure (BinarySATVerifier.accepts w mask) "returned mask failed the original verifier"
  let some p:=SpectralRawFormula.parse w | return 0
  let F:=p.formula
  let s:=slots F
  let bank:=build s F
  let mut checked:=0
  for mask in [:2^p.names.length] do
    let a:=fun (i : Fin p.names.length)=>mask.testBit i.val
    let count:=orbitCount ((successor bank a).toArray.map Fin.val)
    let failed:=F.countP fun row=> !(row.eval a)
    ensure (count==1+s*failed && inspect bank a==(count==1)) "numeric orbit census disagrees with the setting"
    checked:=checked+1
  return checked

private def frame (xs : List Word) : Word := xs.foldr (fun x tail=>true::(x++tail)) [false]

private def graphs : IO Unit := do
  let jointly : CNF (Fin 2):=[[(0,true),(1,true)],[(0,false),(1,false)]]
  let noSetting : CNF (Fin 2):=jointly++[[(0,true),(1,false)],[(0,false),(1,true)]]
  for (w,expected) in [(HistoryCNF.serialize jointly,true),(HistoryCNF.serialize noSetting,false),
      (HistoryCNF.serialize (twoUnits true),true),
      (HistoryCNF.serialize (twoUnits false),false),
      (HistoryCNF.serialize ([] : CNF (Fin 0)),true),
      (HistoryCNF.serialize ([[]] : CNF (Fin 0)),false),([],false)] do
    let raw:=graphFile w
    ensure (TourSwitchWord.decode raw).isSome "writer produced invalid directed degree"
    let out:=TourSwitchRawBranch.solve raw
    ensure (out.isSome==expected) "ordinary Hamiltonian reader disagrees"
    if let some next:=out then
      ensure (TourSwitchRawBranch.verify raw next) "emitted successor failed on the public graph"
    IO.println s!"{w.length} source bits → {raw.length} graph bits; tour {out.isSome}."

def run : IO Unit := do
  let lits : List (Fin 2 × Bool):=[(0,false),(0,true),(1,false),(1,true)]
  let clauses:=[[]]++lits.map (fun l=>[l])++lits.flatMap (fun a=>lits.map (fun b=>[a,b]))
  let formulas : List (CNF (Fin 2)) :=[[]]++clauses.map (fun c=>[c])++clauses.flatMap (fun c=>clauses.map (fun e=>[c,e]))
  let mut settings:=0
  for F in formulas do
    let yes:=(List.range 4).any fun bits=>F.eval (fun i=>bits.testBit i.val)
    settings:=settings+(←audit (HistoryCNF.serialize F) yes)
  let spelling (sign : Bool) (digits : List Bool) := sign::frame (digits.map (fun b=>[b]))
  let long:=List.replicate 80 false++[true]
  let row (l : Word):=frame [l]
  let largeYes:=frame [row (spelling true long),row (spelling true (long++[false,false]))]
  let largeNo:=frame [row (spelling true long),row (spelling false (long++[false,false]))]
  for (w,yes) in [(largeYes,true),(largeNo,false),([],false),([true],false),([false,true],false)] do
    let _←audit w yes
  IO.println s!"Compared {formulas.length} formulas and {settings} packed settings with independent walks."
  graphs

end ClauseRouterChecks

def main : IO Unit := ClauseRouterChecks.run
