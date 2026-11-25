import PhysicalPnp.TernaryOrientationPrism
import PhysicalPnp.WiringTernaryGreedy

/-! In the dense affine chart of oriented edge differences, normalization
at a vertex produces one distinct form per neighbor. On the cubic prisms
the repository's actual sparsity-based reader therefore returns none. -/
namespace PhysicalPnp.TernaryOrientation

open WiringTernary (Form Chart active monic entries greedy)

def difference (i j : Fin d) : Form d :=
  ⟨0,Vector.ofFn fun k => (if k=i then 1 else 0)-(if k=j then 1 else 0)⟩

theorem difference_eval (i j : Fin d) (x : WiringTernary.Point d) : (difference i j).eval x=x i-x j := by
  simp [Form.eval,difference,Vector.get,sub_mul,ite_mul,Finset.sum_sub_distrib]

private theorem difference_injective (i : Fin d) : Function.Injective (difference i) := by
  intro a b eq
  by_contra ne
  have atA := congrArg (fun A : Form d => A.coef.get a) eq
  by_cases same : a=i
  · subst i; simp [difference,Vector.get,ne] at atA
  · simp [difference,Vector.get,ne,same] at atA

private theorem monic_source {i j : Fin d} (distinct : i≠j) : monic i (difference i j)=difference i j := by
  simp [monic,difference,Vector.get,WiringTernary.reciprocal,Form.scale,distinct]

private theorem monic_target {i j : Fin d} (distinct : i≠j) : monic j (difference i j)=difference j i := by
  have pivot : (difference i j).coef.get j = -1 := by simp [difference,Vector.get,distinct.symm]
  rw [monic,pivot]
  simp only [WiringTernary.reciprocal,Form.scale,difference,mul_zero,Form.mk.injEq,true_and]
  apply congrArg (fun f : Fin d → WiringTernary.Scalar => Vector.ofFn f)
  funext k
  simp [Vector.get,neg_sub]

def chart (index : V ≃ Fin d) (edges : Fin m ≃ E) (G : Graph V E) : Chart m d :=
  Vector.ofFn fun e => difference (index (G.src (edges e))) (index (G.dst (edges e)))

theorem chart_point (index : V ≃ Fin d) (edges : Fin m ≃ E) (G : Graph V E) (x : WiringTernary.Point d) :
    WiringTernary.NowhereZero (WiringTernary.realize (chart index edges G) x) ↔ Proper G (x ∘ index) := by
  have atRow (i : Fin m) : WiringTernary.realize (chart index edges G) x i=x (index (G.src (edges i)))-x (index (G.dst (edges i))) := by
    simp [WiringTernary.realize,chart,Vector.get,difference_eval]
  simp only [WiringTernary.NowhereZero,atRow,Proper,Function.comp_apply,sub_ne_zero]
  exact edges.forall_congr_right (q:=fun e => x (index (G.src e)) ≠ x (index (G.dst e)))

private theorem forward_entry (index : V ≃ Fin d) (edges : Fin m ≃ E) (G : Graph V E) (e : E) :
    difference (index (G.src e)) (index (G.dst e))∈entries (chart index edges G) := by
  simpa [chart,Vector.get] using WiringTernary.entry_mem (chart index edges G) (edges.symm e)

private theorem active_neighbor (index : V ≃ Fin d) (edges : Fin m ≃ E) (G : Graph V E) (v w : V) (distinct : v≠w)
    (near : ∃ e,((G.src e=v ∧ G.dst e=w) ∨ (G.src e=w ∧ G.dst e=v))) :
    difference (index v) (index w) ∈active (index v) (entries (chart index edges G)) := by
  have h : index v≠index w := index.injective.ne distinct
  rw [active,List.mem_dedup,List.mem_map]
  obtain ⟨e,⟨src,dst⟩|⟨src,dst⟩⟩ := near
  · refine ⟨_,List.mem_filter.mpr ⟨forward_entry index edges G e,?_⟩,?_⟩
    · simp [src,dst,difference,Vector.get,h]
    · simpa [src,dst] using monic_source h
  · refine ⟨_,List.mem_filter.mpr ⟨forward_entry index edges G e,?_⟩,?_⟩
    · simp [src,dst,difference,Vector.get,h]
    · simpa [src,dst] using monic_target h.symm

/-- Look up the pivot exponents directly from the indexed source file. -/
def countedKey (index : V ≃ Fin d) (edges : Fin m ≃ E) (G : Graph V E) : TernaryGridPolynomial.Key d :=
  Vector.ofFn fun j => reduced (∑i : Fin m,if index (G.src (edges i))=j then 1 else 0)

theorem countedKey_eq [Fintype E] [DecidableEq V] (index : V ≃ Fin d) (edges : Fin m ≃ E) (G : Graph V E) :
    countedKey index edges G=key index (outdegree G) := by
  apply Vector.ext
  intro j hj
  simp only [countedKey,key,Vector.getElem_ofFn,outdegree,census_apply]
  apply congrArg reduced
  apply Fintype.sum_equiv edges
  intro e
  simp [index.eq_symm_apply]

namespace Prism

/-- Consecutive sites in the two rings, followed in the edge file by
all rungs. Both equivalences are executable. -/
def numbers (m : ℕ) : Node m ≃ Fin (2*(m+1)) :=
  (Equiv.sigmaEquivProd Bool (Fin (m+1))).trans ((finTwoEquiv.symm.prodCongr (Equiv.refl _)).trans finProdFinEquiv)

def identifiers (m : ℕ) : Fin (2*(m+1)+(m+1)) ≃ Arc m :=
  ((Equiv.sumCongr (numbers m) (Equiv.refl _)).trans finSumFinEquiv).symm

theorem active_three (m : ℕ) (hm : 2≤m) (index : Node m ≃ Fin d) (edges : Fin e ≃ Arc m) (v : Node m) :
    3≤(active (index v) (entries (chart index edges (board m)))).length := by
  let into : Node m ↪ Form d := ⟨fun w => difference (index v) (index w),(difference_injective _).comp index.injective⟩
  have incl : (neighbors m v).map into ⊆ (active (index v) (entries (chart index edges (board m)))).toFinset := by
    intro f mem
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp mem
    have near := (mem_neighbors m v w).mp hw
    have distinct : v≠w := by
      rintro rfl
      obtain ⟨u,⟨src,dst⟩|⟨src,dst⟩⟩ := near <;> exact proper m (by omega) u (by rw [src,dst])
    exact List.mem_toFinset.mpr (active_neighbor index edges _ v w distinct near)
  have h := (Finset.card_le_card incl).trans (List.toFinset_card_le _)
  simpa [cubic m hm v] using h

theorem greedy_none (m : ℕ) (hm : 2≤m) (index : Node m ≃ Fin d) (edges : Fin e ≃ Arc m) :
    greedy (chart index edges (board m))=none := by
  cases d with
  | zero => exact (index ⟨false,0⟩).elim0
  | succ d =>
    let fs := entries (chart index edges (board m))
    have none : (List.finRange (d+1)).find? (fun j => decide ((active j fs).length≤2))=Option.none := by
      apply List.find?_eq_none.mpr
      intro j _
      have large : 3≤(active j fs).length := by simpa [fs] using active_three m hm index edges (index.symm j)
      simp [show ¬(active j fs).length≤2 by omega]
    dsimp [fs] at none
    simp only [greedy,WiringTernary.discover,none]
    rfl

end Prism
end PhysicalPnp.TernaryOrientation
