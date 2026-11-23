import PhysicalPnp.IsingGeometry
import PhysicalPnp.IsingGrid

/-! Microscopic signed Ising bonds on the routed lattice. A link has two
signed literals; constants at either end give a field or a fixed cost. -/

namespace PhysicalPnp.IsingLayout

open PlanarSpinGrid (Bit State Problem)
open IsingGates (Bond Lit)
open private split_chain from PhysicalPnp.DecoratedLayout

abbrev Network (v m : ℕ) := Edge v m → Bond (Bit v m)
abbrev Link := DecoratedLayout.Bond

def liftLit (n : ℕ) : Lit (Bit v m) → Lit (Spin v m n)
  | .const b => .const b
  | .spin a neg => .spin (.inl a) neg

@[simp] theorem lift_eval (l : Lit (Bit v m)) (x : Configuration v m n) :
    (liftLit n l).eval x=l.eval (base x) := by cases l <;> rfl

private theorem lift_source (l : Lit (Bit v m)) (s : Spin v m n) :
    (liftLit n l).source=some s ↔ ∃ a, l.source=some a ∧ s=.inl a := by
  cases l <;> simp [liftLit,Lit.source,eq_comm]

def pair (G : Network v m) : (n : ℕ) → Edge v m → Link n → Bond (Spin v m n)
  | 0, e, _ => ⟨liftLit 0 (G e).left,liftLit 0 (G e).right⟩
  | n+1, e, .inl _ => ⟨liftLit (n+1) (G e).left,.spin (.inr (e,0)) false⟩
  | _+1, e, .inr (.inl k) => ⟨.spin (.inr (e,k.castSucc)) false,.spin (.inr (e,k.succ)) false⟩
  | n+1, e, .inr (.inr _) => ⟨.spin (.inr (e,Fin.last n)) false,liftLit (n+1) (G e).right⟩

def energy (G : Network v m) (n : ℕ) (x : Configuration v m n) :=
  ∑ e, ∑ b : Link n, (pair G n e b).cost x

theorem unit_cost (G : Network v m) (n : ℕ) (e : Edge v m) (b : Link n) (x : Configuration v m n) :
    (pair G n e b).cost x ≤ 1 := IsingGates.cost_le _ _

theorem wire_energy (G : Network v m) (n : ℕ) (e : Edge v m) (x : Configuration v m n) :
    (∑ b : Link n, (pair G n e b).cost x) =
      HotChain.energy n ((G e).left.eval (base x)) ((G e).right.eval (base x)) (aux x e) := by
  cases n with
  | zero => change (∑ _ : Unit, _) = _; simp [pair,Bond.cost,HotChain.energy]
  | succ n =>
    change (∑ b : Unit ⊕ Fin n ⊕ Unit, (pair G (n+1) e b).cost x) = _
    simp only [Fintype.sum_sum_type,Fintype.sum_unique,pair,Bond.cost,lift_eval]
    exact (split_chain n _ _ (aux x e)).symm

theorem layout_energy (G : Network v m) (n : ℕ) (z : Field v m n) :
    energy G n (fieldEquiv v m n z) =
      ∑ e, HotChain.energy n ((G e).left.eval z.1) ((G e).right.eval z.1) (z.2 e) := by
  apply Finset.sum_congr rfl
  intro e _
  exact wire_energy G n e (fieldEquiv v m n z)

/-- Reindexing every excited configuration preserves the weight of an
arbitrary observable of the original spins. Set the observable to one for Z. -/
theorem weighted_sum {R : Type*} [CommSemiring R] (G : Network v m) (n : ℕ)
    (obs : State v m → R) (z : R) :
    (∑ x : Configuration v m n, obs (base x)*z^energy G n x) =
      ∑ s : Field v m n, obs s.1*z^(∑ e, HotChain.energy n ((G e).left.eval s.1)
        ((G e).right.eval s.1) (s.2 e)) := by
  rw [← (fieldEquiv v m n).sum_comp (fun x : Configuration v m n => obs (base x)*z^energy G n x)]
  apply Finset.sum_congr rfl
  intro s _
  rw [field_base,layout_energy]

theorem link_count (v m n : ℕ) :
    Fintype.card (Edge v m × Link n) = PlanarSpinGrid.cap v m*9*(n+1) := by
  rw [Fintype.card_prod,edge_count,DecoratedLayout.bond_count]

/-- The grid compiler places each variable literal at the relevant end of
its straight or folded route. Constants impose no placement condition. -/
def EndsAt (D : Problem v m) (G : Network v m) := ∀ (e : Edge v m) (b : Bool) (a : Bit v m),
  ((G e).endpoint b).source=some a → PlanarSpinGrid.loc a=terminal D e.1 b

def start : (n : ℕ) → Link n → ℕ
  | 0, _ => 0
  | _+1, .inl _ => 0
  | _+1, .inr (.inl k) => k.val+1
  | n+1, .inr (.inr _) => n+1

private theorem original_at (D : Problem v m) (G : Network v m) (h : EndsAt D G)
    (n : ℕ) (e : Edge v m) (b : Bool) (s : Spin v m n)
    (src : (liftLit n ((G e).endpoint b)).source=some s) :
    point (place D s)=origin n (terminal D e.1 b) := by
  obtain ⟨a,ha,rfl⟩ := (lift_source _ _).mp src
  rw [place_base,h e b a ha]

private theorem aux_at (D : Problem v m) (e : Edge v m) (k : Fin n) (s : Spin v m n)
    (src : (Lit.spin (.inr (e,k)) false).source=some s) :
    point (place D s)=path D n e.1 (k.val+1) := by
  obtain rfl := Option.some.inj src
  exact place_aux D e k

theorem endpoint_at (D : Problem v m) (G : Network v m) (h : EndsAt D G) (n : ℕ) (e : Edge v m)
    (l : Link n) (b : Bool) (s : Spin v m n) (src : ((pair G n e l).endpoint b).source=some s) :
    point (place D s)=path D n e.1 (start n l + if b then 1 else 0) := by
  cases n with
  | zero =>
    cases b
    · simpa [start,first] using original_at D G h 0 e false s src
    · simpa [start,last] using original_at D G h 0 e true s src
  | succ n =>
    rcases l with _|k|_
    · cases b
      · simpa [start,first] using original_at D G h (n+1) e false s src
      · exact aux_at D e 0 s src
    · cases b
      · exact aux_at D e k.castSucc s src
      · exact aux_at D e k.succ s src
    · cases b
      · exact aux_at D e (Fin.last n) s src
      · simpa [start,last] using original_at D G h (n+1) e true s src

/-- Each signed two-spin term joins the same site or neighboring sites. -/
theorem nearest_neighbor (D : Problem v m) (G : Network v m) (h : EndsAt D G) (n : ℕ) (e : Edge v m)
    (l : Link n) (a b : Spin v m n) (ha : (pair G n e l).left.source=some a)
    (hb : (pair G n e l).right.source=some b) : Near (point (place D a)) (point (place D b)) := by
  rw [endpoint_at D G h n e l false a ha,endpoint_at D G h n e l true b hb]
  exact successive D n e.1 (start n l)

private def finalLink : (n : ℕ) → Link n
  | 0 => ()
  | _+1 => .inr (.inr ())

def Uses (q : Bond V) (a : V) := q.left.source=some a ∨ q.right.source=some a

private theorem uses_base (G : Network v m) (n : ℕ) (e : Edge v m) (l : Link n) (a : Bit v m) :
    Uses (pair G n e l) (.inl a) ↔
      (l=DecoratedLayout.firstBond n ∧ (G e).left.source=some a) ∨
      (l=finalLink n ∧ (G e).right.source=some a) := by
  cases n with
  | zero => cases l; simp [Uses,pair,lift_source,finalLink,DecoratedLayout.firstBond]
  | succ n =>
    rcases l with ⟨⟩|k|⟨⟩ <;> cases hl : (G e).left <;> cases hr : (G e).right <;>
      simp [Uses,pair,hl,hr,liftLit,Lit.source,finalLink,DecoratedLayout.firstBond,reduceCtorEq]
    all_goals intro h; cases h

theorem single_leaf (G : Network v m) (a : Bit v m) (e₀ : Edge v m)
    (left : ∀ e, (G e).left.source=some a ↔ e=e₀) (right : ∀ e, (G e).right.source≠some a)
    (n : ℕ) (e : Edge v m) (l : Link n) :
    Uses (pair G n e l) (.inl a) ↔ e=e₀ ∧ l=DecoratedLayout.firstBond n := by
  rw [uses_base,left]
  simp [right,and_comm]

open LocalReferenceSpin (Formula)
open PlanarVerifierReadout (problem rows columns columns_pos refRow)

theorem verifier_ends (F : Formula d) : EndsAt (problem F) (IsingGrid.bond F) := by
  rintro ⟨f,s⟩ b a h
  have old := IsingGrid.endpoint_mem_support F (f,s) b a h
  cases f with
  | horizontal i j =>
    by_cases hs : s=0 <;> cases b <;>
      simp [IsingGrid.horizontal_bond,hs,IsingGates.idle,Bond.endpoint,Lit.source] at h <;> subst a <;> rfl
  | vertical i j p =>
    by_cases hs : s=0 <;> cases b <;>
      simp [IsingGrid.vertical_bond,hs,IsingGates.idle,Bond.endpoint,Lit.source] at h <;> subst a <;> rfl
  | bind j p =>
    cases port : (problem F).port j p with
    | none =>
      simp [PlanarSpinGrid.support,port] at old
      subst a
      cases b <;> simp [terminal,anchor,DecoratedLayout.anchor,PlanarSpinGrid.loc,port]
    | some i =>
      simp [PlanarSpinGrid.support,port] at old
      rcases old with rfl|rfl <;> cases b <;>
        simp [terminal,anchor,DecoratedLayout.anchor,PlanarSpinGrid.loc,port]
  | gate j =>
    simp [PlanarSpinGrid.support] at old
    rcases old with rfl|rfl|rfl <;> cases b <;> rfl

theorem verifier_nearest (F : Formula d) (n : ℕ) (e : IsingGrid.Edge F) (l : Link n)
    (a b : Spin (rows F) (columns F) n) (ha : (pair (IsingGrid.bond F) n e l).left.source=some a)
    (hb : (pair (IsingGrid.bond F) n e l).right.source=some b) :
    Near (point (place (problem F) a)) (point (place (problem F) b)) :=
  nearest_neighbor _ _ (verifier_ends F) n e l a b ha hb

abbrev referenceEdge (F : Formula d) : IsingGrid.Edge F := (.horizontal (refRow F) ⟨0,columns_pos F⟩,0)

theorem reference_incident_iff (F : Formula d) (n : ℕ) (e : IsingGrid.Edge F) (l : Link n) :
    Uses (pair (IsingGrid.bond F) n e l) (.inl (IsingGrid.readBit F)) ↔
      e=referenceEdge F ∧ l=DecoratedLayout.firstBond n := by
  apply single_leaf
  · intro edge
    exact ⟨fun h => (IsingGrid.end_spin F edge).mp (Or.inl h),fun h => by subst edge; rfl⟩
  · intro edge h
    obtain rfl : edge=referenceEdge F := (IsingGrid.end_spin F edge).mp (Or.inr h)
    have ne := Fin.succ_ne_zero (⟨0,columns_pos F⟩ : Fin (columns F))
    exact ne (PlanarSpinGrid.Bit.horizontal.inj (Option.some.inj h)).2

def referenceNeighbor (F : Formula d) : (n : ℕ) → Spin (rows F) (columns F) n
  | 0 => .inl (.horizontal (refRow F) (⟨0,columns_pos F⟩ : Fin (columns F)).succ)
  | _+1 => .inr (referenceEdge F,0)

theorem reference_pair (F : Formula d) (n : ℕ) :
    pair (IsingGrid.bond F) n (referenceEdge F) (DecoratedLayout.firstBond n) =
      ⟨.spin (.inl (IsingGrid.readBit F)) false,.spin (referenceNeighbor F n) false⟩ := by
  cases n <;> rfl

end PhysicalPnp.IsingLayout
