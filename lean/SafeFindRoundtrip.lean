import SafeFindHandoff

/-! Data only. Compare actual Lean output, including helper bits, with
the independent signed printer under two naming permutations. -/
open SafeFind SafeFind.Strip SafeFind.Print

private def bits (n m : ℕ) := (List.range n).map fun j => m.testBit j

private def packBits (v : Word) :=
  String.mk (v.map fun b => if b then '1' else '0')

private def showGroup (n : ℕ) : IO Unit := do
  let m := 2*n
  let k := spacing (2*n) m
  let rs := frame n []
  for t in List.range (2^n) do
    let v := rails (bits n t)
    let mainWord := concatenate k v true rs
    let extra := List.replicate (2 * (3*k*m - 5*(2*n)*m)) false
    IO.println s!"raw {n} {t} {packBits (mainWord++extra)}"

private def gated (u : ℕ) : Source :=
  if u=4 then (2,[[]]) else (2,[[(0,u.testBit 0)],[(1,u.testBit 1)]])

private def showRows (a l : ℕ) (p : Source) : IO Unit := do
  let rs := chart a l p
  IO.println s!"matrix {a} {l} {period a l p} {helpers a l p} {rs.length}"
  for r in rs do
    let line := " ".intercalate (r.2.map toString)
    IO.println s!"{if r.1 then 1 else 0} {line}"
  for j in List.range l do
    IO.println s!"release {j} {location a l p (releaseKey j)}"
  for u in candidates p.1 do
    let mark := location a l p (banKey a (names a) u)
    IO.println s!"ban {u.1.1} {u.1.2} {u.2.1.toNat} {u.2.2.toNat} {mark}"

def main : IO Unit := do
  for n in [2,3] do showGroup n
  for u in List.range 5 do
    showRows 1 1 (gated u)
    for t in List.range 4 do
      IO.println s!"lift {u} {t} {packBits (emit 1 1 0 (bits 2 t))}"
      if u=t then
        IO.println s!"true {u} {packBits (emit 1 1 1 (bits 2 t))}"
  showRows 2 1 (8,[[]])
  IO.println s!"larger {packBits (emit 2 1 0 (bits 8 91))}"
