import PhysicalPnp.IncidenceBagColorCycle
import PhysicalPnp.IncidenceBagFormulaFootprint

/-! Count the complete incidence construction, including every slot
introduction, signed occurrence, forget step and join. -/
namespace PhysicalPnp.IncidenceBag.Color

open Formula (nodes occurrences)
open private pins empty from PhysicalPnp.IncidenceBagColor
open private close_nodes rows_nodes from PhysicalPnp.IncidenceBagFormulaFootprint

private theorem pin_nodes (t : Tree n 0) (k : ℕ) (labels : Fin k → Fin n) :
    nodes (pins t k labels)=nodes t+2*k := by
  induction k with
  | zero => simp [pins]
  | succ k ih =>
    change nodes (pins t k (Fin.tail labels))+1+1=_
    rw [ih]
    omega

private theorem occurrences_constraints (es : Edges n) : occurrences (constraints es)=2*es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change 2+occurrences (constraints es)=2*(es.length+1)
    omega

theorem component_nodes (es : Edges n) : nodes (component es)=4*n+4*es.length+1 := by
  rw [component,close_nodes,pin_nodes,rows_nodes,occurrences_constraints]
  simp [constraints]
  omega

private theorem empty_nodes (n : ℕ) : nodes (empty n)=n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => change nodes (empty n)+1=_; omega

theorem layer_nodes (es : Edges n) (k : ℕ) :
    nodes (layers es k)=n+1+k*(4*n+4*es.length+2) := by
  induction k with
  | zero => simpa [layers] using empty_nodes n
  | succ k ih =>
    change nodes (component es)+nodes (layers es k)+1=_
    rw [component_nodes,ih]
    ring

theorem cycle_nodes (k : ℕ) :
    nodes (layers (Cycle.edges k) 2)=17*(Cycle.size k)+5 := by
  rw [layer_nodes]
  simp [Cycle.edges]
  omega

end PhysicalPnp.IncidenceBag.Color
