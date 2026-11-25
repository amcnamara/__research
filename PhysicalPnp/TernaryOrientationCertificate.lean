import PhysicalPnp.TernaryOrientationCycles

/-! A public chart supplies the order of each directed cycle and a height
for every block. The verifier tests parity, strict height increase, unique
bridge sources, and (for an external edge file) both endpoints of every edge. -/
namespace PhysicalPnp.TernaryOrientation.Cycles

variable {B J : Type*} [Fintype B] [DecidableEq B] [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem outdegree_eq (len : B → ℕ) (bridge : Graph (Vertex len) J) (v : Vertex len) :
    outdegree (graph len bridge) v=1+(Finset.univ.filter fun j => bridge.src j=v).card := by
  rw [outdegree,census_apply,Fintype.sum_sum_type]
  change (∑ w,if w=v then 1 else 0)+(∑ j,if bridge.src j=v then 1 else 0)=_
  simp

omit [DecidableEq J] in
theorem small_of_injective (len : B → ℕ) (bridge : Graph (Vertex len) J) (unique : Function.Injective bridge.src)
    (v : Vertex len) : outdegree (graph len bridge) v≤2 := by
  rw [outdegree_eq]
  have cap : (Finset.univ.filter fun j => bridge.src j=v).card≤1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact unique ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  omega

def audit (len : B → ℕ) (bridge : Graph (Vertex len) J) (height : B → ℕ) : Bool :=
  decide ((∀ b,(len b+1)%2=0) ∧ (∀ j,height (bridge.src j).1<height (bridge.dst j).1) ∧
    ∀ i j,bridge.src i=bridge.src j → i=j)

theorem audit_ok (len : B → ℕ) (bridge : Graph (Vertex len) J) (height : B → ℕ) :
    audit len bridge height=true ↔ (∀ b,Even (len b+1)) ∧
      (∀ j,height (bridge.src j).1<height (bridge.dst j).1) ∧ Function.Injective bridge.src := by
  simp only [audit,decide_eq_true_eq,Nat.even_iff,Function.Injective]

theorem accepted (len : B → ℕ) (bridge : Graph (Vertex len) J) (height : B → ℕ) (pass : audit len bridge height=true) :
    ∃ x,Proper (graph len bridge) x := by
  obtain ⟨even,forward,injective⟩ := (audit_ok ..).mp pass
  apply colorable_of_coefficient _ (small_of_injective len bridge injective)
  rw [even_coefficient _ len bridge height forward even]
  exact pow_ne_zero _ (by decide)

def checkEdges {len : B → ℕ} {V E : Type*} [DecidableEq V] (vertices : Vertex len ≃ V) (edges : Edge len J ≃ E)
    (bridge : Graph (Vertex len) J) (G : Graph V E) : Bool :=
  decide (∀ e,G.src (edges e)=vertices ((graph len bridge).src e) ∧ G.dst (edges e)=vertices ((graph len bridge).dst e))

theorem original {V E : Type*} [DecidableEq V] (len : B → ℕ) (bridge : Graph (Vertex len) J) (height : B → ℕ)
    (vertices : Vertex len ≃ V) (edges : Edge len J ≃ E) (G : Graph V E) (pass : audit len bridge height=true)
    (record : checkEdges vertices edges bridge G=true) : ∃ x,Proper G x := by
  obtain ⟨x,h⟩ := accepted len bridge height pass
  refine ⟨x ∘ vertices.symm,?_⟩
  intro e
  obtain ⟨u,rfl⟩ := edges.surjective e
  simp only [checkEdges,decide_eq_true_eq] at record
  have pair := record u
  simpa [Function.comp_def,pair.1,pair.2] using h u

end PhysicalPnp.TernaryOrientation.Cycles
