import PhysicalPnp.AnchoredWordEdge
import PhysicalPnp.AnchoredGrid
import PhysicalPnp.GridWitnessOrderFiles
import PhysicalPnp.OraclePhysicalDiagonal
import PhysicalPnp.MachineReduction

/-! No variable order allows a small dictionary preserving the individual
assignments of the ordinary square-grid CNF. Its all-false assignment is a
known witness on every file. -/
namespace PhysicalPnp.AnchoredWord.Grid

open GridWitnessOrder

def Exact (o : AnchoredGrid.Order m) (rules : List Ban) : Prop :=
  ∀ a : Site m → Bool, Valid rules (List.ofFn (a ∘ o)) ↔
    BinarySATVerifier.accepts (file m) (nativeMask a) = true

theorem bound (o : AnchoredGrid.Order m) (rules : List Ban) (exact_ : Exact o rules)
    (c : AnchoredGrid.Certificate o d) : 2^d ≤ rules.length := by
  let near (i j : Fin (m*m)) := Adj (o i) (o j)
  have sound (a : Fin (m*m) → Bool) :
      Valid rules (List.ofFn a) ↔ Records.Independent near a := by
    have eq := (exact_ (a ∘ o.symm)).trans (native_iff (a ∘ o.symm))
    simp only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at eq
    rw [eq]
    constructor
    · intro safe i j edge
      simpa [Function.comp_def] using safe (o i) (o j) edge
    · intro safe i j edge
      exact safe (o.symm i) (o.symm j) (by simpa [near] using edge)
  exact (Nat.pow_le_pow_right (by decide : 0<2) c.size).trans
    (Records.edge_bound near (fun _ _ => adj_symm) (fun _ => adj_irrefl _) _ _ c.edge _
      c.inside c.left_free c.right_free c.independent rules sound)

theorem every_order (m : ℕ) (hm : 2≤m) (o : AnchoredGrid.Order m)
    (rules : List Ban) (exact_ : Exact o rules) : 2^((m-10)/4) ≤ rules.length :=
  (AnchoredGrid.by_side o hm).elim (bound o rules exact_)

private theorem file_cap (m : ℕ) : (file m).length ≤ 1+(2*(m*m)+3)*(6*m*m) := by
  apply (file_length m).trans
  have digits : (m*m).size ≤ m*m := Nat.size_le.mpr Nat.lt_two_pow_self
  gcongr
  omega

theorem superpolynomial (p : Polynomial ℕ) (fromSize : ℕ) :
    ∃ m > fromSize, HistoryCNF.BinarySAT (file m) ∧
      ∀ (o : AnchoredGrid.Order m) (rules : List Ban), Exact o rules → p.eval (file m).length < rules.length := by
  let side : Polynomial ℕ := 4*Polynomial.X+10
  let cap : Polynomial ℕ := 1+(2*(side*side)+3)*(6*side*side)
  obtain ⟨d, beyond, scale⟩ := OraclePhysical.fresh_length (p.comp cap) fromSize
  let m := 4*d+10
  have size : p.eval (1+(2*(m*m)+3)*(6*m*m)) < 2^d := by
    simpa [cap,side,m,Polynomial.eval_comp] using scale
  refine ⟨m, by dsimp [m]; omega, file_yes m, fun o rs ok => ?_⟩
  have lower := every_order m (by dsimp [m]; omega) o rs ok
  rw [show (m-10)/4=d by dsimp [m]; omega] at lower
  exact ((MachineReduction.mono p (file_cap m)).trans_lt size).trans_le lower

end PhysicalPnp.AnchoredWord.Grid
