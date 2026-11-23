import PhysicalPnp.GroundReadoutBinary
import PhysicalPnp.SignedGroundMedian

/-! Pair projections of a Boolean ternary relation and their direct
compilation into the public two-literal readout format. The general
bijunctive characterization is due to Schaefer, *The complexity of
satisfiability problems* (1978), https://doi.org/10.1145/800133.804350. -/

namespace PhysicalPnp.GroundReadoutGate

open SignedGroundMedian (combine middle)

abbrev Triple := Fin 3 → Bool
abbrev Predicate := Triple → Bool

def Closed (r : Predicate) : Prop :=
  ∀ x y z, r x=true → r y=true → r z=true → r (combine middle x y z)=true

/- The index of a projection is the coordinate it omits. -/
def first (p : Fin 3) : Fin 3 := if p=0 then 1 else 0
def second (p : Fin 3) : Fin 3 := if p=2 then 1 else 2
def complete (p : Fin 3) (a b missing : Bool) (j : Fin 3) : Bool :=
  if j=first p then a else if j=second p then b else missing

def project (r : Predicate) (p : Fin 3) (a b : Bool) : Bool :=
  r (complete p a b false) || r (complete p a b true)

def fromPairs (r : Predicate) (x : Triple) : Prop :=
  ∀ p, project r p (x (first p)) (x (second p))=true

theorem complete_self (p : Fin 3) (x : Triple) :
    complete p (x (first p)) (x (second p)) (x p) = x := by
  funext j; fin_cases p <;> fin_cases j <;> rfl

theorem accepts_pairs (r : Predicate) (x : Triple) (h : r x=true) : fromPairs r x := by
  intro p
  have hit := congrArg r (complete_self p x)
  rw [h] at hit
  cases hx : x p <;> rw [hx] at hit <;> simp [project,hit]

private theorem project_witness (r : Predicate) (p : Fin 3) (a b : Bool)
    (h : project r p a b=true) : ∃ t, r (complete p a b t)=true := by
  rcases Bool.or_eq_true_iff.mp h with l|t
  · exact ⟨false,l⟩
  · exact ⟨true,t⟩

private theorem assemble (x h : Triple) :
    let w := fun p => complete p (x (first p)) (x (second p)) (h p)
    combine middle (w 0) (w 1) (w 2) = x := by
  funext j
  fin_cases j
  · exact (show ∀ a b : Bool, middle a b b=b from by decide) (h 0) (x 0)
  · exact (show ∀ a b : Bool, middle a b a=a from by decide) (x 1) (h 1)
  · exact (show ∀ a b : Bool, middle a a b=a from by decide) (x 2) (h 2)

theorem accepts_iff_pairs (r : Predicate) (closed : Closed r) (x : Triple) :
    r x=true ↔ fromPairs r x := by
  refine ⟨accepts_pairs r x,?_⟩
  intro proj
  choose w hw using fun p => project_witness r p _ _ (proj p)
  have hit := closed _ _ _ (hw 0) (hw 1) (hw 2)
  simpa only [assemble x w] using hit

private theorem median_pair : ∀ a b c u v w : Bool,
    (middle a b c,middle u v w)=(a,u) ∨ (middle a b c,middle u v w)=(b,v) ∨
      (middle a b c,middle u v w)=(c,w) := by decide

theorem pairs_closed (r : Predicate) (x y z : Triple)
    (hx : fromPairs r x) (hy : fromPairs r y) (hz : fromPairs r z) :
    fromPairs r (combine middle x y z) := by
  intro p
  let i := first p
  let j := second p
  have proj := median_pair (x i) (y i) (z i) (x j) (y j) (z j)
  let test := fun v : Bool × Bool => project r p v.1 v.2
  rcases proj with h|h|h
  · exact (congrArg test h).trans (hx p)
  · exact (congrArg test h).trans (hy p)
  · exact (congrArg test h).trans (hz p)

/-- Every pair must occur in some accepting row of the table. Three
possibly different rows suffice because their majority recovers all inputs. -/
theorem closed_iff_pairs (r : Predicate) :
    Closed r ↔ ∀ x, r x=true ↔ fromPairs r x := by
  refine ⟨accepts_iff_pairs r,?_⟩
  intro h x y z hx hy hz
  exact (h _).mpr (pairs_closed r x y z ((h _).mp hx) ((h _).mp hy) ((h _).mp hz))

abbrev Spec := Fin 3 × Bool × Bool

def specs : List Spec := (List.finRange 3).flatMap fun p =>
  [(p,false,false),(p,false,true),(p,true,false),(p,true,true)]

private theorem spec_mem (p : Fin 3) (a b : Bool) : (p,a,b)∈specs := by
  fin_cases p <;> cases a <;> cases b <;> decide

def ban (addr : Fin 3 → Fin n) (s : Spec) : GroundReadoutBinary.Clause n :=
  ((addr (first s.1),!s.2.1),(addr (second s.1),!s.2.2))

private def absent (r : Predicate) (s : Spec) := !(project r s.1 s.2.1 s.2.2)

/-- A forbidden choice of two bits emits the clause that excludes it.
All twelve potential clauses are considered, including for an empty relation. -/
def emit (r : Predicate) (addr : Fin 3 → Fin n) : List (GroundReadoutBinary.Clause n) :=
  (specs.filter (absent r)).map (ban addr)

theorem emit_bound (r : Predicate) (addr : Fin 3 → Fin n) : (emit r addr).length≤12 := by
  simp only [emit,List.length_map]
  exact List.length_filter_le ..

private theorem ban_test (addr : Fin 3 → Fin n) (s : Spec) (x : Fin n→Bool) :
    GroundReadoutBinary.clause (ban addr s) x=true ↔
      ¬ (x (addr (first s.1))=s.2.1 ∧ x (addr (second s.1))=s.2.2) := by
  have truth : ∀ a b c d : Bool, ((a == !b) || (c == !d))=true ↔ ¬(a=b ∧ c=d) := by decide
  exact truth ..

theorem emit_pairs (r : Predicate) (addr : Fin 3 → Fin n) (x : Fin n→Bool) :
    GroundReadoutBinary.holds (emit r addr) x ↔ fromPairs r (x ∘ addr) := by
  constructor
  · intro h p
    let s : Spec := (p,x (addr (first p)),x (addr (second p)))
    by_contra bad
    have forbidden : absent r s=true := by
      simpa [absent,s,Function.comp_apply] using bad
    have mem := List.mem_map_of_mem (f:=ban addr)
      (List.mem_filter.mpr ⟨spec_mem p _ _,forbidden⟩)
    exact ((ban_test addr s x).mp (h _ mem)) ⟨rfl,rfl⟩
  · intro h c hc
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hc
    apply (ban_test addr s x).mpr
    intro ⟨l,t⟩
    have yes := h s.1
    change project r s.1 (x (addr (first s.1))) (x (addr (second s.1)))=true at yes
    rw [l,t] at yes
    simpa [absent,yes] using (List.mem_filter.mp hs).2

theorem emit_exact (r : Predicate) (closed : Closed r) (addr : Fin 3 → Fin n) (x : Fin n→Bool) :
    GroundReadoutBinary.holds (emit r addr) x ↔ r (x ∘ addr)=true :=
  (emit_pairs r addr x).trans (accepts_iff_pairs r closed _).symm

theorem binary_closed (cs : List (GroundReadoutBinary.Clause n)) (x y z : Fin n → Bool)
    (hx : GroundReadoutBinary.holds cs x) (hy : GroundReadoutBinary.holds cs y)
    (hz : GroundReadoutBinary.holds cs z) :
    GroundReadoutBinary.holds cs (combine middle x y z) := by
  intro c hc
  let i := c.1.1
  let j := c.2.1
  let test := fun v : Bool × Bool => (v.1 == c.1.2) || (v.2 == c.2.2)
  rcases median_pair (x i) (y i) (z i) (x j) (y j) (z j) with h|h|h
  · exact (congrArg test h).trans (hx c hc)
  · exact (congrArg test h).trans (hy c hc)
  · exact (congrArg test h).trans (hz c hc)

theorem closed_iff_binary (r : Predicate) :
    Closed r ↔ ∃ cs : List (GroundReadoutBinary.Clause 3), cs.length≤12 ∧
      ∀ x, GroundReadoutBinary.holds cs x ↔ r x=true := by
  refine ⟨fun h => ⟨emit r id,emit_bound r id,fun x => emit_exact r h id x⟩,?_⟩
  rintro ⟨cs,_,h⟩ x y z hx hy hz
  exact (h _).mp (binary_closed cs x y z ((h _).mpr hx) ((h _).mpr hy) ((h _).mpr hz))

end PhysicalPnp.GroundReadoutGate
