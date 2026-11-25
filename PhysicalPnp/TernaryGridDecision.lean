import PhysicalPnp.TernaryGridProduct
import PhysicalPnp.WiringTernaryEliminate

/-! On any positive ternary wiring, Gaussian elimination supplies the
factors. The final coefficient test decides either outcome, including
consistent affine systems whose points all use every field symbol. -/
namespace PhysicalPnp.TernaryGridPolynomial

open WiringResidue (Wiring formula)

def asFactor (A : WiringTernary.Form d) : Factor d :=
  ⟨A.bias, (List.ofFn (fun i : Fin d => (i,A.coef.get i))).filter (fun term => term.2!=0)⟩

theorem asFactor_eval (A : WiringTernary.Form d) (x : Point d) : (asFactor A).eval x=A.eval x := by
  have prune (l : List (Fin d×Scalar)) :
      ((l.filter (fun u=>u.2!=0)).map (fun u=>u.2*x u.1)).sum=(l.map (fun u=>u.2*x u.1)).sum := by
    induction l with
    | nil => rfl
    | cons u tail ih =>
      by_cases empty : u.2=0 <;> simp [empty,ih]
  simp [asFactor,Factor.eval,prune,WiringTernary.Form.eval,List.map_ofFn,List.sum_ofFn,Function.comp_def]

def chartFactors (C : WiringTernary.Chart n d) := List.ofFn (fun i : Fin n=>asFactor (C.get i))

def runChart (C : WiringTernary.Chart n d) := present (contract (chartFactors C))

theorem runChart_iff (C : WiringTernary.Chart n d) :
    runChart C=true ↔ ∃t, WiringTernary.NowhereZero (WiringTernary.realize C t) := by
  rw [runChart,decides]
  simp [chartFactors,List.mem_ofFn,asFactor_eval,WiringTernary.NowhereZero,WiringTernary.realize]

def run (W : Wiring (Fin n)) := (WiringTernary.eliminate W).any runChart

theorem decides_wiring (W : Wiring (Fin n)) :
    run W=true ↔ HistoryCNF.BinarySAT (HistoryCNF.serialize (formula W)) := by
  cases h : WiringTernary.eliminate W with
  | none => simp [run,h,WiringTernary.impossible W h]
  | some C =>
    rw [WiringTernary.emit_iff_chart W C h]
    simpa [run,h] using runChart_iff C

end PhysicalPnp.TernaryGridPolynomial
