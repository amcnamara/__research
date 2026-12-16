import SafeFindSingleBan

/-! Emit concrete integer triples for comparison with an independently
shuffled printer. The four smaller schedules exercise both polarities,
empty and repeated supports, and a list of appended probes. -/
open SafeFind SafeFind.Strip SafeFind.Print SafeFind.Raw

private def decimal (a : Literal) := (if a.2 then "" else "-") ++ toString (a.1+1)

private def sheet (width : ℕ) (rs : Matrix) (marks : List Literal := []) : IO Unit := do
  let k := spacing width rs.length
  let templates := build k width rs
  let source := packet k templates
  let body := pin source marks
  IO.println s!"signed {width} {k} {rs.length} {body.1} {body.2.length}"
  for r in body.2 do
    IO.println (" ".intercalate (r.map decimal))

private def normal (n : ℕ) : IO Unit := do
  let k := spacing (2*n) (2*n)
  let bans := (edges n).map fun e => Strip.down (address k 0 (e.1,e.2,2))
  sheet (2*n) (frame n []) bans

def main : IO Unit := do
  sheet 1 [(true,[])]
  sheet 2 [(false,[0]),(true,[1,1])]
  sheet 3 [(true,[0,1,2]),(false,[]),(false,[0,2])]
  sheet 3 [(false,[0,1,2]),(true,[]),(true,[1,2])]
  normal 2
  normal 3
