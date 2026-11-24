import PhysicalPnp.ClauseHunterControls
import PhysicalPnp.ClauseHunterSearch

/-! Run the serializations, affine Gaussian counts, initial Prim tree and
bit-pinning reader, then check every emitted mask with the original verifier. -/
namespace HunterCheck

open PhysicalPnp Std.Sat ClauseHunter

private def assertB (b : Bool) (s : String) : IO Unit := unless b do throw (IO.userError s)

private def initial (F : CNF (Fin n)) :=
  let es := ClauseFrontierAffine.constraints F
  let cs := ClauseFrontierAffine.residual F
  let q := ClauseFrontierFlatCount.failureCount es
  let singles := cs.map fun c => q [c]
  let pairs := cs.zipIdx.flatMap fun (c,i) => (cs.drop (i+1)).map fun d => q [c,d]
  (q [],singles,pairs,q cs)

private def check (name : String) (F : CNF (Fin n)) (expected exact : ℕ) : IO Unit := do
  let w := HistoryCNF.serialize F
  let some input := SpectralRawFormula.parse w | throw (IO.userError "parse")
  let models := (List.range (2^n)).filter fun k => F.eval fun i => k.testBit i.val
  let probe := estimate F
  let pre := ClauseFrontierForest.minimum F
  let (ambient,singles,pairs,_) := initial F
  let mask := raw w
  assertB (models.length == exact && probe == expected && estimate input.formula == expected) "source verdict"
  assertB (pre == 0 && mask.isSome == decide (0 < expected)) "old estimate or raw candidate"
  if let some v := mask then assertB (BinarySATVerifier.accepts w v) "private mask rejected"
  IO.println s!"{name}: {w.length} bits; affine {ambient}, singleton sum {singles.sum}, pair sum {pairs.sum}, file-order {pre}, Hunter {probe}, models {models}, accepted raw mask {mask.isSome}."

def main : IO Unit := do
  check "Four-cycle" five 1 2
  for odd in [false,true] do
    let F := matched odd
    let (ambient,singles,pairs,triple) := initial F
    assertB (ambient == 4 && singles == [2,2,2] && pairs == [1,1,1] && triple == (if odd then 0 else 1))
      "parity controls disagree with affine intersection data"
    check (if odd then "Odd" else "Even") F 0 (if odd then 1 else 0)
    IO.println s!"  Individual singles {singles}, pairs {pairs}, triple {triple}."
  assertB ((raw []).isNone && (raw (HistoryCNF.serialize ([] : CNF (Fin 0)))).isSome) "reader endpoints"
end HunterCheck

def main := HunterCheck.main
