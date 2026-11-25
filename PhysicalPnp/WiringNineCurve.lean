import PhysicalPnp.WiringNineReader
import PhysicalPnp.WiringCurveFive

/-! Build the curve coefficient from the nine-position port on the
actual binary input. Only the canonical representative of the nine-level
reading is converted into the five-element field. -/
namespace PhysicalPnp.WiringNinePhase.Curve

open WiringCurve.Five (Scalar)

def coefficient (r : ZMod 9) : Scalar := 3-(r.val:Scalar)

def compile (w : Word) : Option Scalar := (WiringNineReader.port_code w).map coefficient
def trace (w : Word) : Option ℤ := (compile w).map WiringCurve.Five.trace

theorem code (j : ℕ) (b : Bool) : compile (file j b)=some (if b then 3 else 0) := by
  rw [compile,WiringNineReader.port_file]
  cases b <;> decide

theorem count (j : ℕ) (b : Bool) :
    (compile (file j b)).map WiringCurve.Five.points=some (if b then 8 else 6) := by
  rw [code]
  cases b <;> decide

theorem observed (j : ℕ) (b : Bool) : trace (file j b)=some (if b then -2 else 0) := by
  rw [trace,code]
  cases b <;> decide

theorem decision (j : ℕ) (b : Bool) :
    (∃ t, trace (file j b)=some t ∧ t≠0) ↔ HistoryCNF.BinarySAT (file j b) := by
  rw [observed,file_iff]
  cases b <;> simp

theorem measured (j : ℕ) (b : Bool) (r : ZMod 9) (sent : WiringNineReader.port_code (file j b)=some r)
    (θ height : ℝ) (angular : |θ-angle r|≤1/8) (noise : |height-Real.cos θ|≤1/4) :
    (HistoryCNF.BinarySAT (file j b) → 5/8≤height) ∧
    (¬ HistoryCNF.BinarySAT (file j b) → height≤ -1/8) := by
  have eq : diagnostic j b=r := by
    rw [response]
    exact Option.some.inj ((WiringNineReader.port_file j b).symm.trans sent)
  exact sensor j b θ height (by rwa [eq]) noise

end PhysicalPnp.WiringNinePhase.Curve
