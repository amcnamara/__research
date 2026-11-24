import PhysicalPnp.ClauseTwoTerminalRankTrials

/-! Execute the public panel codec, distinct-label Gaussian scan, and matching
trials on bounded examples. The general counts are proved by `Rank.raw_excess`,
`Rank.raw_candidates`, and `Rank.raw_miss`. -/
namespace TwoTerminalRankChecks

open PhysicalPnp ClauseTwoTerminal ClauseSyndrome

private def check (ok : Bool) (msg : String) : IO Unit := unless ok do throw (IO.userError msg)

private def inspect (w : Word) (names expected : ℕ) (verdict : Bool) : IO (ℕ × ℕ) := do
  let some P := Codec.parse (translate w) | throw (IO.userError "panel did not parse")
  let dictionary := Independent.basis P.board
  let dim := Fiber.rank dictionary
  let nullity := Fiber.excess dictionary
  let proposals := (Fiber.scan dictionary P.target).value
  let placed := Fiber.place (Independent.axisCells P.board) proposals
  check (nullity == names && dim + nullity == dictionary.length) "unexpected rank or nullity"
  check (proposals.length == expected) "unexpected binary proposal count"
  check (placed.found.isSome == verdict && HistoryCNF.binarySATLanguage w == verdict) "wrong matching verdict"
  if !verdict then check (placed.attempts == expected) "a rejected candidate was skipped"
  return (proposals.length,placed.attempts)

def main : IO Unit := do
  for n in List.range 4 do
    let d := n+1
    let (_,yes) ← inspect (Rank.unitFile n true) d (2^d) true
    let (proposals,no) ← inspect (Rank.unitFile n false) d (2^d) false
    IO.println s!"Distinct names {d}, binary candidates per file {proposals}. Matching attempts YES {yes}, NO {no}."
  let aliasedWord := BinarySATRaw.code [[([true],true)],[([true,false],false)]]
  discard <| inspect aliasedWord 1 2 false
  discard <| inspect (BinarySATRaw.code [[([true],true)],[]]) 1 0 false
  discard <| inspect (BinarySATRaw.code []) 0 1 true
  IO.println "Checked name aliasing, an empty clause, and the empty formula."

end TwoTerminalRankChecks

def main := TwoTerminalRankChecks.main
