import PhysicalPnp.WarmCavityGraphSize

/-! Full-depth integer evaluation recovers exact odds even when the graph
degree exceeds four. The inverse-precision truncation result uses its separate
degree hypothesis. -/

namespace PhysicalPnp.WarmCavityGraph

theorem exact_at [Fintype V] [DecidableEq V] (d : ℕ) (u : Node V) (enough : u.1.length < d) :
    (WarmCavityMessages.odds (WarmCavityMessages.eval (tree V) d u):ℚ) = odds u.1 u.2 := by
  induction d generalizing u with
  | zero => omega
  | succ d ih =>
    rw [WarmCavityMessages.eval_step (tree V)
      (fun w => ⟨(remove w.2 w.1).field.off_pos,(remove w.2 w.1).field.on_pos⟩),recursion u]
    unfold WarmCavityMessages.aggregate
    congr 2
    apply List.map_congr_left
    intro e he
    exact congrArg (WarmCavityMessages.factor e.1) (ih e.2 (by have h := child_length u e he; omega))

theorem exact_full [Fintype V] [DecidableEq V] (G : Graph V) (v : V) :
    (WarmCavityMessages.odds (WarmCavityMessages.eval (tree V) (G.length+1) (G,v)):ℚ) = odds G v :=
  exact_at (G.length+1) (G,v) (Nat.lt_succ_self G.length)

/-- A frustrated triangle with a two-to-one field on vertex 2. -/
def frustratedTriangle : Graph (Fin 3) :=
  [.bond 0 1 false,.bond 1 2 true,.bond 2 0 false,.field 2 ⟨1,2,by decide,by decide⟩]

theorem triangle_odds : odds frustratedTriangle 0 = 89/82 := by
  rw [← exact_full]
  decide +kernel

end PhysicalPnp.WarmCavityGraph
