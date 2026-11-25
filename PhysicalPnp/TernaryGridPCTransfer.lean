import PhysicalPnp.TernaryGridPCAxioms

/-! A refutation of the additive ternary coordinates translates line by line
to the graph's ordinary color-indicator polynomial calculus. Beyond degree
three, this translation preserves the degree cap exactly. -/
namespace PhysicalPnp.TernaryGridPC

open MvPolynomial

noncomputable section

def translate : Poly V →ₐ[Scalar] Indicators V := aeval coordinate

theorem translate_degree (p : Poly V) : (translate p).totalDegree ≤ p.totalDegree :=
  substitution_degree coordinate coordinate_degree p

theorem simulate (es : List (V × V)) {p : Poly V} {d : ℕ} (h : Derives (GridAxiom es) d p) :
    Derives (IndicatorAxiom es) (max 3 d) (translate p) := by
  induction h with
  | initial given _ =>
    cases given with
    | field v =>
      simpa [translate] using (IndicatorAxiom.field_line es v).weaken (le_max_left 3 d)
    | edge here =>
      simpa [translate] using (IndicatorAxiom.edge_line_coordinate es here).weaken
        ((by decide : 2 ≤ 3).trans (le_max_left 3 d))
  | add _ _ hp hq => simpa using hp.add hq
  | scale a _ hp => simpa [translate] using hp.scale a
  | @variableMul v p prior cap hp =>
    by_cases zero : p = 0
    · subst p
      simpa using hp
    · have room : 1 + p.totalDegree ≤ max 3 d :=
        (degree_variableMul v p zero ▸ cap).trans (le_max_right 3 d)
      have each (i : Fin 3) : (X (v,i) * translate p).totalDegree ≤ max 3 d :=
        (totalDegree_mul ..).trans (by simpa only [totalDegree_X] using
          (Nat.add_le_add_left (translate_degree p) 1).trans room)
      have line := (Derives.variableMul (v,1) hp (each 1)).sub
        (Derives.variableMul (v,2) hp (each 2))
      simpa [translate, coordinate, indicator, sub_mul] using line

theorem refutation (es : List (V × V)) {d : ℕ} (h : Refutes (GridAxiom es) d) :
    Refutes (IndicatorAxiom es) (max 3 d) := by
  simpa using simulate es h

/-- A lower bound on the canonical indicator proof system transfers on the
very same graph. The external supply of hard graphs is a separate premise. -/
theorem lower_bound (es : List (V × V)) {k : ℕ} (above : 3 < k)
    (hard : ∀ d, Refutes (IndicatorAxiom es) d → k ≤ d)
    {d : ℕ} (h : Refutes (GridAxiom es) d) : k ≤ d := by
  have := hard _ (refutation es h)
  omega

end

end PhysicalPnp.TernaryGridPC
