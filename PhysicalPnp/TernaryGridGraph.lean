import PhysicalPnp.TernaryGridDecision
import PhysicalPnp.IncidenceBagColorSATRaw
import PhysicalPnp.HistoryWriterReduction

/-! The full raw SAT language already reduces to nonvanishing of products
of homogeneous factors xᵢ−xⱼ on the ternary grid. The graph is the
repository's checked coloring compiler, including its malformed-input case. -/
namespace PhysicalPnp.TernaryGridPolynomial.Graph

open IncidenceBag.Color (Edges)


def edge (e : Fin n×Fin n) : Factor n := ⟨0, [(e.1,1),(e.2,-1)]⟩

@[simp] theorem edge_value (e : Fin n×Fin n) (x : Point n) : (edge e).eval x=x e.1-x e.2 := by
  simp [edge,Factor.eval,sub_eq_add_neg]

def factors (es : Edges n) := es.map edge

theorem proper_iff (es : Edges n) (x : Point n) :
    value (contract (factors es)) x≠0 ↔ IncidenceBag.Color.SAT.Proper es x := by
  rw [contract_value]
  induction es with
  | nil => simp [factors,IncidenceBag.Color.SAT.Proper]
  | cons e es ih =>
    simp [factors,edge_value,IncidenceBag.Color.SAT.Proper,sub_ne_zero]

theorem graph_iff (g : IncidenceBag.Color.SAT.Board) : present (contract (factors g.edges))=true ↔ g.Three := by
  rw [present_iff,IncidenceBag.Color.SAT.Board.Three,IncidenceBag.Color.SAT.all_vertices]
  exact exists_congr (fun x=>proper_iff _ x)

def language : Language := fun w=>present (contract (factors (IncidenceBag.Color.SAT.raw w).edges))

theorem raw_iff (w : Word) : language w=true ↔ HistoryCNF.BinarySAT w :=
  (graph_iff _).trans (IncidenceBag.Color.SAT.raw_iff _)

theorem compact (w : Word) : (IncidenceBag.Color.SAT.raw w).sites≤2*w.length+4 ∧
    (factors (IncidenceBag.Color.SAT.raw w).edges).length≤3*w.length+6 := by
  simpa [factors] using IncidenceBag.Color.SAT.raw_size w

theorem inP_iff : InP language ↔ PEqualsNP := by
  have eq : language=HistoryCNF.binarySATLanguage := by
    funext w
    exact Bool.eq_iff_iff.mpr ((raw_iff w).trans (HistoryCNF.binarySATLanguage_correct w).symm)
  rw [eq,HistoryWriter.Reduction.raw_sat_iff]

end PhysicalPnp.TernaryGridPolynomial.Graph
