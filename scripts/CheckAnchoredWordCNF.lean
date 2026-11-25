import PhysicalPnp.AnchoredWordCNFSize
import PhysicalPnp.AnchoredWordCNFWork
import PhysicalPnp.AnchoredWordRaw

/-! Run with `lake env lean --run scripts/CheckAnchoredWordCNF.lean`.
The oracle below enumerates assignments and uses the original CNF truth table. -/
open PhysicalPnp AnchoredWordCNF Std.Sat

private def clauses (n : ℕ) : ℕ → List (Clause n)
  | 0 => [[]]
  | m+1 => (List.finRange n).flatMap fun i => [false,true].flatMap fun b =>
      (clauses n m).map ((i,b)::·)

private def assignment (n mask : ℕ) (i : Fin n) := mask.testBit i.val

private def feasible (F : CNF (Fin n)) :=
  (List.range (2^n)).any fun mask => F.eval (assignment n mask)

/-- Direct, independent syntactic eligibility check on unexpanded signed literals. -/
private def affordable (h : ℕ) (c : Clause n) :=
  let names := (c.map Prod.fst).eraseDups
  let interval := (List.finRange n).filter fun i => names.any (· ≤ i) && names.any (i ≤ ·)
  names.any (fun i => c.contains (i,true) && c.contains (i,false)) ||
    decide ((interval.filter fun i => !names.contains i).length ≤ h)

private def checkFormula (h : ℕ) (order : Equiv.Perm (Fin n)) (F : CNF (Fin n)) : IO (ℕ × ℕ) := do
  let expected := (F.relabel order.symm).all (affordable h)
  let compiled := compile h order F
  unless compiled.isSome == expected do throw (IO.userError "eligibility disagrees")
  let some rules := compiled | return (0,0)
  for mask in List.range (2^n) do
    let a := assignment n mask
    unless decide (AnchoredWord.Valid rules (word order a)) == F.eval a do
      throw (IO.userError "rules disagree with input truth table")
  return (1,rules.length)

private def spelling (x : Word) (h : ℕ) (expected : Option Bool) : IO Unit := do
  let r := Work.raw h x
  let describe : Option Loaded → Option (ℕ × List AnchoredWord.Ban) := Option.map fun ⟨n,rs⟩ => (n,rs)
  unless describe r.value == describe (load h x) && r.work ≤ Work.rawBound x.length h do
    throw (IO.userError "metered extraction differs from the public loader or exceeds its budget")
  unless AnchoredWord.Raw.read h x == expected do throw (IO.userError "raw answer differs")

private def typedCensus : IO Unit := do
  let rows := (List.range 4).flatMap (clauses 3)
  let auxiliary : Clause 3 := [(0,false),(2,true)]
  let systems : List (CNF (Fin 3)) := [[]] ++ rows.flatMap fun c => [[c],[auxiliary,c]]
  for h in [0,1,3] do
    let mut successes := 0
    let mut emitted := 0
    for F in systems do
      for order in [1,Equiv.swap (1 : Fin 3) 2,Equiv.swap (0 : Fin 3) 1] do
        let (a,b) ← checkFormula h order F
        successes := successes+a
        emitted := emitted+b
    IO.println s!"three-bit formulas  cap={h}  compilations={3*systems.length}  supported={successes}  assignment checks={8*successes}  rules emitted={emitted}"
  for F in systems do
    spelling (HistoryCNF.serialize F) 3 (some (feasible F))
  IO.println s!"serialized formulas  compared with brute-force SAT={systems.length}"

private def endpointCensus : IO Unit := do
  let mut counts := []
  for k in List.range 9 do
    let F := [Size.ends k]
    let some apart := compile k 1 F | throw (IO.userError "quoted gap budget rejected")
    let some together := compile 0 (Size.pairFirst k) F | throw (IO.userError "adjacent endpoints rejected")
    unless apart.length == 2^k && together.length == 1 do throw (IO.userError "endpoint counts differ")
    if 0 < k && (compile (k-1) 1 F).isSome then throw (IO.userError "below-gap budget accepted")
    counts := counts ++ [(apart.length,together.length)]
  IO.println s!"endpoint rules (original, permuted), gaps 0…8  {counts}"

def main : IO Unit := do
  typedCensus
  endpointCensus
  for x in [[],[true]] do spelling x 0 none
  spelling (HistoryCNF.serialize ([] : CNF (Fin 0))) 0 (some true)
  spelling (HistoryCNF.serialize ([[]] : CNF (Fin 0))) 0 (some false)
  let aliases : CNF (Fin 2) := [[(0,true),(0,true)],[(1,false),(1,true)],[(0,false)]]
  spelling (HistoryCNF.serialize aliases) 0 (some false)
  IO.println "malformed inputs, empty formulas, empty rows, tautologies and repetitions checked"
