import PhysicalPnp.SignedCutFlowSolver

/-! The slack of an arbitrary cut against a feasible unit flow is exactly the
number of residual arcs leaving it. A single computed maximum flow therefore
describes the entire set of minimum terminal cuts by Boolean implications. -/
namespace PhysicalPnp.GroundReadoutFlow

open SignedCutFlow (Digraph Side Flow cap net Valid Closed residualTail residualHead solve)

def residualCapacity (G : Digraph n m) (f : Flow m) (x : Side n) :=
  ∑ e,SignedCutFlow.cross (x (residualTail G f e)) (x (residualHead G f e))

theorem net_slack (G : Digraph n m) (f : Flow m) (x : Side n) :
    (cap G x : ℤ)=net G f x+(residualCapacity G f x : ℤ) := by
  unfold cap net residualCapacity
  rw [Nat.cast_sum,Nat.cast_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  cases h : SignedCutFlow.read f e <;> cases l : x (G.tail e) <;> cases r : x (G.head e) <;>
    norm_num [SignedCutFlow.cross,SignedCutFlow.transfer,SignedCutFlow.jump,SignedCutFlow.bit,residualTail,residualHead,h,l,r]

theorem zero_iff_closed (G : Digraph n m) (f : Flow m) (x : Side n) :
    residualCapacity G f x=0 ↔ Closed G f x := by
  have edge : ∀u v : Bool,SignedCutFlow.cross u v=0 ↔ (u=true → v=true) := by decide
  simp [residualCapacity,Closed,Finset.sum_eq_zero_iff,edge]

theorem cap_decomposition (G : Digraph n m) (s t : Fin n) (ne : s≠t) (x : Side n)
    (hs : x s=true) (ht : x t=false) :
    cap G x=(solve G s t).value+residualCapacity G (solve G s t).flow x := by
  have value := (SignedCutFlow.solve_spec G s t ne).1.feasible x
  have eq := net_slack G (solve G s t).flow x
  rw [value] at eq
  simp [SignedCutFlow.jump,SignedCutFlow.bit,hs,ht] at eq
  exact_mod_cast eq

theorem optimum_iff_closed (G : Digraph n m) (s t : Fin n) (ne : s≠t) (x : Side n)
    (hs : x s=true) (ht : x t=false) :
    cap G x=(solve G s t).value ↔ Closed G (solve G s t).flow x := by
  rw [cap_decomposition G s t ne x hs ht,←zero_iff_closed]
  omega

def Minimum (G : Digraph n m) (s t : Fin n) (x : Side n) :=
  x s=true ∧ x t=false ∧ ∀y : Side n,y s=true → y t=false → cap G x≤cap G y

theorem minimum_iff (G : Digraph n m) (s t : Fin n) (ne : s≠t) (x : Side n) :
    Minimum G s t x ↔ x s=true ∧ x t=false ∧ Closed G (solve G s t).flow x := by
  have cert := (SignedCutFlow.solve_spec G s t ne).1
  constructor
  · rintro ⟨hs,ht,least⟩
    refine ⟨hs,ht,(optimum_iff_closed G s t ne x hs ht).mp (le_antisymm ?_ ?_)⟩
    · exact (least _ cert.source cert.sink).trans_eq cert.tight
    · exact SignedCutFlow.value_le _ _ _ _ cert.feasible x hs ht
  · rintro ⟨hs,ht,closed⟩
    refine ⟨hs,ht,fun y ys yt=>?_⟩
    rw [(optimum_iff_closed G s t ne x hs ht).mpr closed]
    exact SignedCutFlow.value_le _ _ _ _ cert.feasible y ys yt

end PhysicalPnp.GroundReadoutFlow
