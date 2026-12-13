import Std

/-! Two steps used by the required-triangle reduction on measured prisms. -/
namespace RequiredPrismTriangles

/-- In a matching, require both abc and abd to contain an edge. This is
    exactly saturation of a,b with no selected exit. The edge cd is free. -/
theorem paired (ab ac bc ad bd exitA exitB : Nat)
    (a : ab + ac + ad + exitA ≤ 1) (b : ab + bc + bd + exitB ≤ 1)
    (c : ac + bc ≤ 1) (d : ad + bd ≤ 1) :
    (ab + ac + bc = 1 ∧ ab + ad + bd = 1) ↔
      (ab + ac + ad = 1 ∧ ab + bc + bd = 1 ∧ exitA = 0 ∧ exitB = 0) := by
  omega

/-- If t edge-disjoint required triangles have v sites, the incidence
    graph has 3t edges. Connectedness and disjoint matching endpoints
    leave either a tree with one hole or a unicyclic graph without one. -/
theorem sizes (v t : Nat) (conn : v + t ≤ 3*t + 1) (capacity : 2*t ≤ v) :
    (v = 2*t + 1 ∧ v+t = 3*t+1) ∨ (v = 2*t ∧ v+t = 3*t) := by omega

structure Row where
  key : Nat
  rest : List Nat
  demand : Nat

def satisfies (x : Nat → Nat) (r : Row) : Prop :=
  x r.key + (r.rest.map x).sum = r.demand

/-- Each eliminated incidence variable is read from one vertex demand.
    All other variables in this demand were previously solved or pinned. -/
inductive Order (pins : List Nat) : List Row → Prop
  | nil : Order pins []
  | step (r : Row) {rs : List Row} (ok : Order pins rs)
      (h : ∀ i ∈ r.rest, i ∈ pins ∨ i ∈ rs.map Row.key) : Order pins (r :: rs)

/-- Injectivity for arbitrary elimination orders, including the remaining
    tree after the removal and pinning of one cycle incidence. -/
theorem read {pins : List Nat} {rs : List Row} (o : Order pins rs)
    (x y : Nat → Nat) (hp : ∀ i ∈ pins, x i = y i)
    (hx : ∀ r ∈ rs, satisfies x r) (hy : ∀ r ∈ rs, satisfies y r) :
    ∀ i ∈ rs.map Row.key, x i = y i := by
  induction o with
  | nil => simp
  | @step r rs o h ih =>
    have ht := ih (fun v hv => hx v (List.mem_cons_of_mem _ hv))
                  (fun v hv => hy v (List.mem_cons_of_mem _ hv))
    have hm : r.rest.map x = r.rest.map y := by
      apply List.map_congr_left
      intro j hj
      exact (h j hj).elim (hp j) (ht j)
    intro i hi
    rcases List.mem_cons.mp hi with hi | hi
    · subst i
      have a := hx r (List.mem_cons_self ..)
      have b := hy r (List.mem_cons_self ..)
      unfold satisfies at a b
      rw [hm] at a
      exact Nat.add_right_cancel (a.trans b.symm)
    · exact ht i hi

#print axioms paired
#print axioms sizes
#print axioms read
end RequiredPrismTriangles
