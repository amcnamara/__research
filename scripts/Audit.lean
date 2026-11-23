import PhysicalPnp
import Lean.Util.CollectAxioms

/-! Run after building the library. Start from every project theorem, including private
lemmas, and share Lean's axiom dependency walk across them. Compiler-only symbols are
irrelevant unless a logical proof actually depends on them. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if Name.isPrefixOf `PhysicalPnp modName then
      for decl in data.constants do
        if let .thmInfo theoremInfo := decl then
          roots := roots.push theoremInfo.name
  if roots.isEmpty then throwError "No project theorems in the audit"
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run {}
  let standard := #[``propext, ``Classical.choice, ``Quot.sound]
  for dep in state.axioms do
    unless standard.contains dep do
      throwError "Project theorems depend on an unexpected axiom {dep}"
  logInfo m!"Checked {roots.size} compiled theorem declarations. Axioms: {state.axioms.toList}"
