import PhysicalPnp.AnchoredPhaseField

/-! Exercise the raw reader and its actual certificate on square-grid files.
The independent enumerator branches only on occurring numeric names. -/

open PhysicalPnp
open Std.Sat (CNF)
open AnchoredPhaseGrid

/-- Enumerate all assignments to the names actually present, even if
their raw numeric addresses are sparse. -/
private def exhaustive (F : CNF ℕ) : Bool :=
  let ns := (F.flatten.map Prod.fst).eraseDups
  let rows := F.map (fun c=>c.map (fun (i,b)=>(ns.idxOf i,b)))
  (List.range (2^ns.length)).any (fun a=>rows.all (fun c=>c.any (fun (j,b)=>a.testBit j == b)))

private def check (w : Word) (expected : Bool) (enumerate : Bool) : IO Unit := do
  let some F := HistoryCNF.parse w | throw (IO.userError "unexpected malformed input")
  if enumerate then
    unless exhaustive F == expected do throw (IO.userError "independent exhaustive SAT disagrees")
  let r := AnchoredPhaseReader.raw w
  unless r.bit == some expected do throw (IO.userError s!"expected {expected}, got {repr r}")
  match r,Readout.mask w with
  | .yes names,some cert =>
    unless F.all (fun c=>c.any (fun l=>names.contains l.1 == l.2)) do
      throw (IO.userError "named valuation fails an original clause")
    unless cert.length == w.length && BinarySATVerifier.accepts w cert do
      throw (IO.userError "raw verifier rejected the emitted occurrence mask")
  | .no,none => pure ()
  | _,_ => throw (IO.userError "wrong verdict or certificate shape")

private def spread (n : ℕ) : Fin n ↪ Fin (17+3*n) where
  toFun i := ⟨17+3*i.val,by have := i.isLt; omega⟩
  inj' := by
    intro i j e
    have num := congrArg Fin.val e
    change 17+3*i.val=17+3*j.val at num
    exact Fin.ext (by omega)

private def names (n : ℕ) := (Fin.revPerm (n:=n)).toEmbedding.trans (spread n)

/-- Move every shared phase away from its canonical address, rotate the
literals separately in each row, and add redundant high zero digits. -/
private def alternate (F : CNF (Fin n)) : Word :=
  let ns := names n
  let named := (F.relabel (fun i=>(ns i).val)).reverse
  BinarySATRaw.code (named.zipIdx.map (fun (c,j)=>
    (c.rotateLeft (1+j%3)).map (fun (i,b)=>(i.bits++List.replicate (1+j%2) false,b))))

private def census : IO Unit := do
  let grid := List.ofFn (GridWitnessOrder.number 2).symm
  let mut yes := 0
  let mut no := 0
  for a in grid do
    for b in grid do
      if decide (GridWitnessOrder.Adj a b) then
        for c in grid do
          for d in grid do
            let ok := decide (a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ ¬GridWitnessOrder.Adj c d)
            let F := Pins.attach a b c d (AnchoredPhaseGrid.formula 2)
            check (Pins.word a b c d) ok true
            check (alternate F) ok true
            if ok then yes := yes+1 else no := no+1
  unless yes > 0 && no > 0 do throw (IO.userError "both pinned outcomes were required")
  IO.println s!"The side 2 census found {yes} yes and {no} no, each checked on two spellings."

private def physicalPair (k : ℕ) : IO Unit := do
  let left := Latency.late k false
  let right := Latency.late k true
  let differing := ((left.zip right).zipIdx.filter (fun (pair,_) => pair.1 != pair.2)).map Prod.snd
  unless left.length == right.length && differing == [right.length-6] do
    throw (IO.userError "wrong distance to the changed bit on the delayed files")
  let mut costs := #[]
  for b in [false,true] do
    let canonical := Pins.matched k b
    let report := AnchoredPhaseReader.Work.rawReport canonical
    let field := Field.compile (Latency.late k b)
    unless report.value.bit == some b && report.work ≤ 212*(canonical.length+1)^4 do
      throw (IO.userError "wrong verdict or cost on the canonical files")
    unless field.value == some [b] && field.work ≤ 212*(right.length+1)^4+2 do
      throw (IO.userError "the delayed input failed to produce its physical flag")
    costs := costs.push report.work
  IO.println s!"Side {k+3} uses {costs[0]!} and {costs[1]!} indexed operations. Delayed bit at {right.length-6} of {right.length}."

def main : IO Unit := do
  for m in [:5] do
    let F := AnchoredPhaseGrid.formula m
    check (AnchoredPhaseGrid.file m) true (m≤3)
    check (Readout.scramble (names (m*m+1)) F) true (m≤3)
    check (alternate F) true (m≤3)
  IO.println "Unpinned sides 0 through 4 passed on three spellings each."
  for k in [:3] do
    let positive := Pins.matched k true
    let negative := Pins.matched k false
    let flips := (positive.zip negative).countP (fun (a,b)=>a != b)
    unless positive.length == negative.length && flips == 1 do
      throw (IO.userError "matched files do not differ at exactly one bit")
    for b in [false,true] do
      let F := Readout.matchedFormula k b
      check (Pins.matched k b) b (k==0)
      check (Readout.scramble (names ((k+3)*(k+3)+1)) F) b (k==0)
      check (alternate F) b (k==0)
    IO.println s!"Side {k+3} has one changed bit in its {positive.length}-bit canonical pair. Three spellings passed."
    physicalPair k
  census
