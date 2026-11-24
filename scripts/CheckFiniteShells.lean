import PhysicalPnp.ShellCursorTape
import PhysicalPnp.ShellReadoutSAT
import PhysicalPnp.ShellShapeAdvice
import PhysicalPnp.ShellSerial

/-! Compare complete small surface records and raw SAT spellings with the
geometric detectors. Exercise the physical single-head cursor interpreter on
shared writes, a left move at zero, a delimiter, and a certificate. -/
namespace CheckFiniteShells

open PhysicalPnp ShellReadout

private def cube (bits : ℕ) : Record 0 := fun s =>
  bits.testBit (4*s.val.1.val + 2*s.val.2.1.val + s.val.2.2.val)

private def decoded (mixed : Bool) (t : ℕ) := (List.range 256).countP fun i =>
  let x := cube i
  (instrument 0).read (if mixed then encoding 0 x else x) t == x (origin 0)

private def signs := [(false,false),(false,true),(true,false),(true,true)]

private def fileCount (n : ℕ) :=
  let tail : Fin n → Bool := fun _ => false
  let width := Raw.width tail
  let reader := Raw.comparator width (Raw.large tail)
  let hits := fun t => signs.countP fun ab =>
    reader.read (Raw.loaded tail ab.1 ab.2) t == QuantumSearchDecisionRaw.read (Raw.word tail ab.1 ab.2)
  (width,width-4,hits (width-5),hits (width-4))

private inductive Phase | save | copy | atZero (saved : Bool) | sep (saved : Bool) | answer (saved : Bool)

private def comparePair : ShellCursor.Program Bool Bool Phase where
  start := .save
  blank := false
  select q := match q with | .save => false | _ => true
  act q v := match q with
    | .save => ⟨v.raw == .bit true, .right, .inl .copy⟩
    | .copy => ⟨v.work, .left, if v.here false then .inr false else .inl (.atZero v.work)⟩
    | .atZero b => ⟨v.work, .right, if v.zero then .inl (.sep b) else .inr false⟩
    | .sep b => ⟨v.work, .right, if v.here false && v.raw == .delimiter then .inl (.answer b) else .inr false⟩
    | .answer b => ⟨v.work, .stay, .inr (v.raw == .bit b)⟩

private def checkPair (x w : Bool) : IO Unit := do
  let tape := ShellCursor.Tape.table comparePair
  let read := fun t => (tape.run (tape.initialPair [x] [w]) t).ctrl
  match read 24, read 25 with
  | .inl _, .inr answer =>
    unless answer == (x == w) do throw (IO.userError "incorrect paired cursor decision")
  | _, _ => throw (IO.userError "wrong physical cursor halt time")

private def diffusion (d : ℕ) : ShellSerial.Device (d+1) Bool where
  load _ m := m == .bit true
  tick _ mid ports := mid || (List.finRange (d+1)).any (fun i =>
    (ports (i,false)).getD false || (ports (i,true)).getD false)
  read := id

private def checkMesh (d m : ℕ) (x w : Word) : IO Unit := do
  let D := diffusion d
  let row := ShellSerial.load D (m := m) x w
  let old := ShellSerial.render row
  for t in [0,1,2,3] do
    let listed := ShellSerial.run D (ShellSerial.directory (d+1) m) t old
    unless listed.value == ShellSerial.render (ShellSerial.timeline D row t) do
      throw (IO.userError "coordinate evolution differs from the serial sweep")
    unless listed.work ≤ 1+t*ShellSerial.sweepAllowance (d+1) m do
      throw (IO.userError "serial sweep exceeds its proved budget")

def run : IO Unit := do
  unless (decoded false 0, decoded true 0, decoded true 1) == (256,128,256) do
    throw (IO.userError "cube readout census")
  unless fileCount 0 == (11,7,2,4) && fileCount 1 == (18,14,2,4) do
    throw (IO.userError "raw SAT edge readout")
  for ab in signs do checkPair ab.1 ab.2
  for d in [1,2,3] do
    for m in [0,1] do checkMesh d m [false,true] [true]
  for t in [2,3,4] do
    unless ShellSerial.answer ShellShapeAdvice.device 0 t [] [] &&
        !ShellSerial.answer ShellShapeAdvice.device 1 t [] [] do
      throw (IO.userError "uniform shape sensor")
  IO.println "Checked 256 surface records, eight raw SAT files, four paired tape runs and six cubical meshes."

end CheckFiniteShells

def main : IO Unit := CheckFiniteShells.run
