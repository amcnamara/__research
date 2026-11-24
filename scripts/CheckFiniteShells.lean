import PhysicalPnp.ShellCursorTape
import PhysicalPnp.ShellReadoutSAT
import PhysicalPnp.ShellShapeAdvice
import PhysicalPnp.ShellSerial
import PhysicalPnp.ShellFullCompiler
import PhysicalPnp.ShellFullPortTable
import PhysicalPnp.ShellMeasuredInputPair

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

private def runCursor [DecidableEq R] (P : ShellCursor.Program R A Q) (x w : Word) :
    ℕ → Q ⊕ Bool → ShellCursor.Bank R A → Option Bool
  | _, .inr b, _ => some b
  | 0, .inl _, _ => none
  | u+1, .inl q, bank =>
    let next := ShellCursor.step P x w q bank
    runCursor P x w u next.1 next.2

private def checkWriterAndSweep (t : ℕ) : IO Unit := do
  let D := diffusion 1
  let P := ShellGridWriter.program D (ShellSerial.Native.program D)
  let x : Word := [false,false,true]
  let g := ShellSerial.Native.grid 2 1
  let pos := ShellSerial.Native.positions g t 0 0 (fun _ => 0)
  let bank := ShellCursor.Sizing.pack (ShellGridWriter.positions 1 1)
    (⟨pos,fun _ => none⟩ : ShellCursor.Bank _ (ShellGridWriter.Square 2 Bool))
  let limit := ShellGridWriter.allowance 1 1 + ShellSerial.Native.ticks 2 1 t
  let out := runCursor P x [] limit (.inl P.start) bank
  unless out == some (decide (t ≥ 2)) && out == some (ShellSerial.answer D 1 t x []) do
    throw (IO.userError "constructed shell output differs from its physical corner")

private def selector : Machine where
  extraStates := 2
  workSymbols := 0
  transition q s :=
    if q=0 then ⟨.left,.live 1,s⟩ else if q=1 then ⟨.right,.live 2,.inl (.bit false)⟩ else
      ⟨if s=.inl (.bit true) then .right else .stay,.halt true,s⟩

private def checkSelector (bit : Bool) : IO Unit := do
  let test : ShellCursor.Program Bool Unit Unit :=
    ⟨(),(),fun _ => false,fun _ v => ⟨(),.stay,.inr (!v.zero)⟩⟩
  let P := ShellMeasuredInput.pairProgram selector selector false true test
  unless runCursor P [bit] [true] 7 (.inl P.start) (ShellCursor.initial P) == some bit do
    throw (IO.userError "input-dependent selector or negative private tape crossing failed")

namespace CornerPort

open PhysicalPnp.ShellSerial
open private vector_lookup from PhysicalPnp.ShellSerial
open ShellFullPort.Corner

def D : Device 2 Bool where
  load tags mark := (mark==.bit true) ^^ tags (1,true)
  tick _ a ports := a ^^ (ports (0,true)).getD false ^^ (ports (0,false)).getD false ^^
    (ports (1,true)).getD false ^^ (ports (1,false)).getD false
  read := id

def materialize (m : ℕ) (r : Site 2 m→State Bool) : Vector (Option (State Bool)) (volume 2 m) :=
  Vector.ofFn fun j=>(site? ((number m 2).symm j)).map r

def inspect (m : ℕ) (s : Vector (Option (State Bool)) (volume 2 m)) (p : Site 2 m) :=
  (s.get (number m 2 p.val)).getD blank

theorem get_mat (m : ℕ) (r : Site 2 m→State Bool) (p : Site 2 m) :
    inspect m (materialize m r) p=r p := by
  simp only [inspect,materialize,vector_lookup,Equiv.symm_apply_apply,site_on]
  rfl

def sim (m : ℕ) (c : ℕ→Command) : ℕ→Vector (Option (State Bool)) (volume 2 m)
  | 0=>materialize m (fun _=>blank)
  | t+1=>let old:=sim m c t
         materialize m (fun p=>table D (walls p.val) (drive p (c t)) (inspect m old p)
           (fun z=>(neighbor p z).map (inspect m old)))

theorem same (m : ℕ) (c : ℕ→Command) (t : ℕ) : inspect m (sim m c t)=physical D m c t := by
  induction t with
  | zero => funext p; exact get_mat ..
  | succ t ih => funext p; rw [sim,get_mat,ih]; rfl

def words : ℕ→List Word
  | 0=>[[]]
  | k+1=>(words k).flatMap (fun w=>[false::w,true::w])

def report (m : ℕ) (L W : ℕ) : Nat×Nat := Id.run do
  let mut good:=0
  let mut total:=0
  for x in words L do
    for w in words W do
      for t in [0,1,2,3] do
        let u:=2*(L+1+W)
        let c:=commands x w u
        let obs:=ShellFullPort.Wave.visible ((inspect m (sim m c (u+1+3*t)) (origin 1 m)).2)
        if obs==some (answer D m t x w) then good:=good+1
        total:=total+1
  return (good,total)

end CornerPort

def run : IO Unit := do
  unless (decoded false 0, decoded true 0, decoded true 1) == (256,128,256) do
    throw (IO.userError "cube readout census")
  unless fileCount 0 == (11,7,2,4) && fileCount 1 == (18,14,2,4) do
    throw (IO.userError "raw SAT edge readout")
  for ab in signs do checkPair ab.1 ab.2
  for d in [1,2,3] do
    for m in [0,1] do checkMesh d m [false,true] [true]
  for t in [0,1,2] do checkWriterAndSweep t
  for b in [false,true] do checkSelector b
  for m in [0,1,2,3,4] do
    unless CornerPort.report m 2 2 == (64,64) do
      throw (IO.userError "single-corner serial loading disagrees with the installed shell")
  for t in [2,3,4] do
    unless ShellSerial.answer ShellShapeAdvice.device 0 t [] [] &&
        !ShellSerial.answer ShellShapeAdvice.device 1 t [] [] do
      throw (IO.userError "uniform shape sensor")
  IO.println "Checked 256 surface records, eight SAT files, four paired tape runs, six meshes, three complete write-and-sweep runs, two input-dependent selectors, and 320 single-corner installations."

end CheckFiniteShells

def main : IO Unit := CheckFiniteShells.run
