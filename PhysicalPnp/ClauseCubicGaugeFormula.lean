import PhysicalPnp.ClauseCubicGaugeFace
import PhysicalPnp.ClauseSparseEliminatePadding
import PhysicalPnp.EqualityChainCutEnergy

/-! A change of Boolean coordinates on a public clause file preserves its
row lengths and carries its entire violation energy through the same involution. -/

namespace PhysicalPnp.ClauseCubicGauge

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)

abbrev switchedFormula (g : Bits n) (F : Formula n) := ClauseSparseEliminate.gauge g F

private theorem switched_row (g x : Bits n) (c : CNF.Clause (Fin n)) :
    CNF.Clause.eval x (c.map (fun l=>(l.1,l.2 ^^ g l.1))) = c.eval (switch g x) := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    rcases l with ⟨i,b⟩
    simp only [List.map_cons,CNF.Clause.eval_cons,ih]
    cases hg : g i <;> cases hx : x i <;> cases b <;> simp [switch,hg,hx]

theorem switch_formula_eval (g x : Bits n) (F : Formula n) :
    (switchedFormula g F).eval x = F.eval (switch g x) := by
  simp [switchedFormula,ClauseSparseEliminate.gauge,CNF.eval,List.all_map,Function.comp_def,switched_row]

theorem switch_formula_violations (g x : Bits n) (F : Formula n) :
    EqualityChainCut.violations (switchedFormula g F) x = EqualityChainCut.violations F (switch g x) := by
  simp [switchedFormula,ClauseSparseEliminate.gauge,EqualityChainCut.violations,
    List.filter_map,Function.comp_def,switched_row]

theorem switch_formula_width (g : Bits n) (F : Formula n) {d : ℕ} (small : ∀c∈F,c.length≤d) :
    ∀c∈switchedFormula g F,c.length≤d := by
  intro c member
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp member
  simpa only [List.length_map] using small e he

end PhysicalPnp.ClauseCubicGauge
