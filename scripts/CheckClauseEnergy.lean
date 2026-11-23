import PhysicalPnp.ClauseSpectralControls
import PhysicalPnp.ClauseEnergyPolynomial

/-! Reproduce the small exhaustive cross-check with
`lake env lean --run scripts/CheckClauseEnergy.lean`. -/

open PhysicalPnp
open LocalReferenceSpin (Formula)
open Std.Sat.CNF (Clause)

private def grammar : Formula 3 :=
  [[],[(0,true)],[(0,false)],[(1,true)],[(1,false)],[(2,true)],[(2,false)],
   [(0,true),(1,true),(2,true)],[(0,false),(1,false),(2,false)],
   [(0,true),(1,false)],[(0,false),(1,true)],[(0,true),(0,true),(0,false)]]

private def multisets : ℕ → Formula 3 → List (Formula 3)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, c::cs => (multisets k (c::cs)).map (c::·) ++ multisets (k+1) cs

private structure Tally where
  tested : ℕ := 0
  satisfiable : ℕ := 0
  witnesses0 : ℕ := 0
  witnesses1 : ℕ := 0
  counts0 : ℕ := 0
  counts1 : ℕ := 0
  affineDecided : ℕ := 0
  deriving Repr

private def bit (b : Bool) := if b then 1 else 0

private def check (total : Tally) (F : Formula 3) : IO Tally := do
  let brute := ((List.range 8).filter fun b => F.eval fun i => b.testBit i.val).length
  let w := ClauseSpectralSearch.witness F
  let q := ClauseSpectralCount.count F
  let w0 := w 0
  let w1 := w 1
  let q0 := q 0
  let q1 := q 1
  let affine := ClauseEnergyPolynomial.solve F
  let valid := match affine with
    | .found a => F.eval a
    | .unsat => brute==0
    | .unknown => true
  let complete := F.length>2 || (w1.isSome == (0<brute) && q1 == some (brute:ℚ))
  unless [w0,w1].all (·.all F.eval) && [q0,q1].all (·.all (·==(brute:ℚ))) && complete && valid do
    throw (IO.userError s!"Incorrect answer on {repr F}")
  return { tested := total.tested+1, satisfiable := total.satisfiable+bit (0<brute)
           witnesses0 := total.witnesses0+bit w0.isSome, witnesses1 := total.witnesses1+bit w1.isSome
           counts0 := total.counts0+bit q0.isSome, counts1 := total.counts1+bit q1.isSome
           affineDecided := total.affineDecided+bit (match affine with | .unknown => false | _ => true) }

def main : IO Unit := do
  let formulas := (List.range 4).flatMap (fun k => multisets k grammar)
  let total ← formulas.foldlM check {}
  unless total.tested==455 do throw (IO.userError s!"Unexpected corpus size {total.tested}")
  IO.println (repr total)
