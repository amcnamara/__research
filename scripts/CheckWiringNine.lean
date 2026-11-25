import PhysicalPnp.WiringNineReaderNative
import PhysicalPnp.WiringNineReaderWork
import PhysicalPnp.WiringCrossedNamesSpelling

/-! Run with `lake env lean --run scripts/CheckWiringNine.lean`. -/
open PhysicalPnp

private def renamed (j : ℕ) (b : Bool) : Word :=
  let n := WiringCrossingDefect.cells j*6
  let F := SharingCircle.formula (SharingCircle.rot n) (WiringNinePhase.program j b)
  let name (u : SharingCircle.Site n) := 19+31*(n*4-1-(finProdFinEquiv u).val)
  BinarySATRaw.code (WiringCrossedNames.spelling 2 (F.relabel name))

private def test (w : Word) (b : Bool) (title : String) : IO Unit := do
  let expected : ZMod 9 := if b then 0 else 3
  let code := WiringNineReader.port_code w
  let sat := WiringNineReader.verdict w
  unless code==some expected && sat==some b do
    throw (IO.userError s!"{title} produced {code.map ZMod.val}, {sat}")
  IO.println s!"{title}, bits={w.length}, phase={expected.val}, SAT={b}"

private def offStation (i : Fin 3) : WiringCrossingDefect.Reader.Station ℕ :=
  let h := 7*i.val
  ⟨⟨h,h+1,h+2⟩,⟨h+3,h+5,h+6⟩,⟨h+4,h+5,h+6⟩⟩

private def outside := WiringCrossingDefect.Reader.mounted (List.ofFn offStation)
private def collision := BinarySATRaw.code (WiringCrossedNames.spelling 0 outside)

private theorem off_family :
    HistoryCNF.BinarySAT collision ∧ WiringNineReader.port_code collision=some 3 ∧
      WiringNineReader.verdict collision=none := by
  have parsed : HistoryCNF.parse collision=some outside := by
    rw [collision,BinarySATRaw.parse_code,WiringCrossedNames.spelling_eq]
  refine ⟨⟨outside,parsed,fun v=>decide (v%7=0 ∨ v%7=5),by decide⟩,?_,?_⟩
  · simp only [WiringNineReader.port_code,parsed,outside,WiringCrossingDefect.Reader.parse_mounted,
      Bind.bind,Option.bind]
    decide
  · simp only [WiringNineReader.verdict,parsed,Option.some_bind,WiringNineReader.decideFormula,
      outside,WiringCrossingDefect.Reader.parse_mounted,Bind.bind,Option.bind]
    decide

def main : IO Unit := do
  for j in [0,1,2] do
    for b in [false,true] do
      let w := WiringNinePhase.file j b
      test w b s!"canonical {WiringCrossingDefect.cells j} cells"
      let expected : ZMod 9 := if b then 0 else 3
      unless WiringNineReader.Native.codeAt w==expected do
        throw (IO.userError "streaming phase disagrees")
      if j≤1 then test (renamed j b) b s!"renamed {WiringCrossingDefect.cells j} cells"
      if j=0 then
        let v := renamed j b
        let budget := WiringNineReader.Work.raw v
        let checked := WiringNineReader.Work.decision v
        unless budget.value==some expected && checked.value==some b do
          throw (IO.userError "indexed preparation or decision disagrees")
        IO.println s!"single renamed cell, preparation={budget.work}, checked decision={checked.work}"
        let M := WiringNineReader.Native.machine 0
        unless (M.run (M.initial w []) (w.length+1)).control==.halt b do
          throw (IO.userError "single-head tape readout disagrees")
  for w in [(renamed 0 false).dropLast, WiringNinePhase.file 0 true ++ [false]] do
    unless (WiringNineReader.port_code w).isNone && (WiringNineReader.verdict w).isNone do
      throw (IO.userError "malformed file accepted")
  let w := collision
  unless outside.eval (fun v=>decide (v%7=0 ∨ v%7=5)) && WiringNineReader.port_code w==some 3 &&
      (WiringNineReader.verdict w).isNone do throw (IO.userError "off-family SAT control disagrees")
  IO.println s!"off-family three-station SAT control, bits={w.length}, phase=3, checker abstains"
