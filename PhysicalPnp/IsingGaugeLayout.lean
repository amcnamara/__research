import PhysicalPnp.IsingGaugeGeometry
import PhysicalPnp.IsingGaugeGrid
import PhysicalPnp.IsingPaths
import PhysicalPnp.FixedBathVerifier

/-! A field-free microscopic lattice for the signed verifier with local gauges.
Every endpoint is a dynamical Boolean spin together with a polarity. -/

namespace PhysicalPnp.IsingGaugeLayout

open LocalReferenceSpin (Formula)
open PlanarVerifierReadout (problem rows columns)
open IsingLayout (Link point Near)
open IsingGates (Bond Lit)
open private split_chain from PhysicalPnp.DecoratedLayout

private def original (n : ℕ) (q : Vertex v m × Bool) : Spin v m n × Bool := (.inl q.1,q.2)
private def hidden (e : Edge v m) (k : Fin n) : Spin v m n × Bool := (.inr (e,k),false)

def signedPort (F : Formula d) : (n : ℕ) → IsingGaugeGrid.Edge F → Link n → Bool →
    Spin (rows F) (columns F) n × Bool
  | 0, e, _, b => original 0 (IsingGaugeGrid.port F e b)
  | n+1, e, .inl _, false => original (n+1) (IsingGaugeGrid.port F e false)
  | _+1, e, .inl _, true => hidden e 0
  | _+1, e, .inr (.inl k), false => hidden e k.castSucc
  | _+1, e, .inr (.inl k), true => hidden e k.succ
  | n+1, e, .inr (.inr _), false => hidden e (Fin.last n)
  | n+1, e, .inr (.inr _), true => original (n+1) (IsingGaugeGrid.port F e true)

private def literal (p : X × Bool) := Lit.spin p.1 p.2

def pair (F : Formula d) (n : ℕ) (e : IsingGaugeGrid.Edge F) (l : Link n) : Bond (Spin (rows F) (columns F) n) :=
  ⟨literal (signedPort F n e l false),literal (signedPort F n e l true)⟩

theorem endpoint_variable (F : Formula d) (n : ℕ) (e : IsingGaugeGrid.Edge F) (l : Link n) (b : Bool) :
    ((pair F n e l).endpoint b).source=some (signedPort F n e l b).1 := by cases b <;> rfl

/-- With a nonempty chain even repeated or equal macro endpoints give actual
two-spin microscopic terms, since every consecutive pair is distinct. -/
theorem distinct (F : Formula d) (n : ℕ) (e : IsingGaugeGrid.Edge F) (l : Link (n+1)) :
    (signedPort F (n+1) e l false).1 ≠ (signedPort F (n+1) e l true).1 := by
  rcases l with _|k|_
  · intro eq; cases eq
  · intro eq
    have indices : k.castSucc=k.succ := congrArg Prod.snd (Sum.inr.inj eq)
    have vals := congrArg Fin.val indices
    simp at vals
  · intro eq; cases eq

def energy (F : Formula d) (n : ℕ) (x : Configuration (rows F) (columns F) n) :=
  ∑ e, ∑ l : Link n, (pair F n e l).cost x

def ends (F : Formula d) (s : IsingGaugeGrid.State F) (e : IsingGaugeGrid.Edge F) (b : Bool) :=
  (IsingGaugeGrid.endpoint F e b).eval s

theorem wire_energy (F : Formula d) (n : ℕ) (e : IsingGaugeGrid.Edge F) (x : Configuration (rows F) (columns F) n) :
    (∑ l : Link n, (pair F n e l).cost x) =
      HotChain.energy n (ends F (base x) e false) (ends F (base x) e true) (aux x e) := by
  cases n with
  | zero => change (∑ _ : Unit, _) = _; rw [Fintype.sum_unique]; rfl
  | succ n =>
    change (∑ l : Unit ⊕ Fin n ⊕ Unit, (pair F (n+1) e l).cost x) = _
    simp only [Fintype.sum_sum_type,Fintype.sum_unique]
    exact (split_chain n _ _ (aux x e)).symm

theorem layout_energy (F : Formula d) (n : ℕ) (z : Field (rows F) (columns F) n) :
    energy F n (fieldEquiv _ _ n z) = IsingPaths.microEnergy (ends F) n z := by
  apply Finset.sum_congr rfl
  intro e _
  exact wire_energy F n e (fieldEquiv _ _ n z)

theorem weighted_sum {R : Type*} [CommSemiring R] (F : Formula d) (n : ℕ) (obs : IsingGaugeGrid.State F → R) (z : R) :
    (∑ x : Configuration (rows F) (columns F) n, obs (base x)*z^energy F n x) =
      ∑ s : Field (rows F) (columns F) n, obs s.1*z^IsingPaths.microEnergy (ends F) n s := by
  rw [← (fieldEquiv _ _ n).sum_comp (fun x : Configuration (rows F) (columns F) n => obs (base x)*z^energy F n x)]
  apply Finset.sum_congr rfl
  intro s _
  rw [field_base,layout_energy]

theorem area (F : Formula d) (n : ℕ) :
    Fintype.card (IsingLayout.Rectangle (rows F) (columns F) n)=PlanarVerifierReadout.cells F*(n+1)^2 := by
  rw [IsingLayout.area]
  unfold PlanarVerifierReadout.cells
  ring

/-- Evaluate the polynomial at the raw input length. The macro rectangle has
at most r cells, its signed grid has at most 11r edges, and the dilation acts
on both axes. -/
noncomputable def areaBudget (V : Machine) (s p : Polynomial ℕ) :=
  let r := PlanarVerifierReadout.resourcePolynomial V s p
  r*(s+1+2*(11*r)+1)^2

theorem verifier_area (V : Machine) (s p : Polynomial ℕ) (x : Word) :
    let w := s.eval x.length
    let F := ParsimoniousCNF.verifierCNF V x w (p.eval x.length)
    let n := FixedBathVerifier.length w (Fintype.card (IsingGaugeGrid.Edge F))
    Fintype.card (IsingLayout.Rectangle (rows F) (columns F) n) ≤ (areaBudget V s p).eval x.length := by
  let w := s.eval x.length
  let F := ParsimoniousCNF.verifierCNF V x w (p.eval x.length)
  let r := (PlanarVerifierReadout.resourcePolynomial V s p).eval x.length
  let n := FixedBathVerifier.length w (Fintype.card (IsingGaugeGrid.Edge F))
  have rectangle : PlanarVerifierReadout.cells F ≤ r :=
    (PlanarSpinGrid.grid_area _ _).symm.le.trans (PlanarVerifierReadout.verifier_resources V s p x).1
  have edges : Fintype.card (IsingGaugeGrid.Edge F) ≤ 11*r := (IsingGaugeGrid.verifier_resources V s p x).2
  have size := (FixedBathVerifier.calibration w (Fintype.card (IsingGaugeGrid.Edge F))).2.2
  have dilation : n+1 ≤ w+1+2*(11*r)+1 := by dsimp only [n]; omega
  change Fintype.card (IsingLayout.Rectangle (rows F) (columns F) n) ≤ _
  rw [area]
  simpa only [areaBudget,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_one,
    Polynomial.eval_ofNat,w,r] using Nat.mul_le_mul rectangle (Nat.pow_le_pow_left dilation 2)

theorem spin_count (F : Formula d) (n : ℕ) :
    Fintype.card (Spin (rows F) (columns F) n)=
      Fintype.card (IsingGaugeGrid.Vertex F)+Fintype.card (IsingGaugeGrid.Edge F)*n := by
  change Fintype.card (IsingGaugeGrid.Vertex F ⊕ IsingGaugeGrid.Edge F × Fin n)=_
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]

theorem link_count (F : Formula d) (n : ℕ) :
    Fintype.card (IsingGaugeGrid.Edge F × Link n) = Fintype.card (IsingGaugeGrid.Edge F)*(n+1) := by
  rw [Fintype.card_prod,DecoratedLayout.bond_count]

private theorem port_at (F : Formula d) (e : IsingGaugeGrid.Edge F) (b : Bool) :
    location (IsingGaugeGrid.port F e b).1=terminal (problem F) e b := by
  have loc (a : IsingGaugeGrid.Vertex F) : location a=IsingGaugeGrid.location F a := by cases a <;> rfl
  rw [loc]
  rcases e with e|t
  · exact IsingGaugeGrid.old_port_at F e b
  · rw [IsingGaugeGrid.tie_port_at]
    rcases t with ⟨r,c⟩|⟨r,c⟩ <;> cases b <;> rfl

theorem endpoint_at (F : Formula d) (n : ℕ) (e : IsingGaugeGrid.Edge F) (l : Link n) (b : Bool) :
    point (place (problem F) (signedPort F n e l b).1)=
      path (problem F) n e (IsingLayout.start n l + if b then 1 else 0) := by
  have lo (j : ℕ) (s : Bool) := (place_base (problem F) j (IsingGaugeGrid.port F e s).1).trans
    (congrArg (IsingLayout.origin j) (port_at F e s))
  cases n with
  | zero =>
    cases b
    · simpa [signedPort,original,IsingLayout.start,first] using lo 0 false
    · simpa [signedPort,original,IsingLayout.start,last] using lo 0 true
  | succ n =>
    rcases l with _|k|_
    · cases b
      · simpa [signedPort,original,IsingLayout.start,first] using lo (n+1) false
      · exact place_aux _ e 0
    · cases b
      · exact place_aux _ e k.castSucc
      · exact place_aux _ e k.succ
    · cases b
      · exact place_aux _ e (Fin.last n)
      · simpa [signedPort,original,IsingLayout.start,last] using lo (n+1) true

theorem nearest_neighbor (F : Formula d) (n : ℕ) (e : IsingGaugeGrid.Edge F) (l : Link n) :
    Near (point (place (problem F) (signedPort F n e l false).1))
      (point (place (problem F) (signedPort F n e l true).1)) := by
  rw [endpoint_at,endpoint_at]
  exact successive (problem F) n e (IsingLayout.start n l)

abbrev referenceEdge (F : Formula d) : IsingGaugeGrid.Edge F := .inl (IsingLayout.referenceEdge F)
abbrev readBit (F : Formula d) : IsingGaugeGrid.Vertex F := .inl (IsingGrid.readBit F)

/-- At arbitrary wire length both members of the relative readout occupy
the same fine lattice site on independent tracks. -/
theorem read_ports_colocated (F : Formula d) (n : ℕ) :
    place (problem F) (Sum.inl (β := Edge (rows F) (columns F) × Fin n) (readBit F)) =
      place (problem F) (.inl (.inr (IsingGaugeGrid.referenceSite F))) := rfl

private theorem read_port (F : Formula d) (e : IsingGaugeGrid.Edge F) (b : Bool) :
    (IsingGaugeGrid.port F e b).1=readBit F ↔ e=referenceEdge F ∧ b=false := by
  rcases e with e|t
  · have old : (IsingGaugeGrid.port F (.inl e) b).1=readBit F ↔
        (IsingGrid.endpoint F e b).source=some (IsingGrid.readBit F) := by
      cases h : IsingGrid.endpoint F e b <;> simp [IsingGaugeGrid.port,IsingGaugeGrid.convert,readBit,h,Lit.source]
    rw [old]
    constructor
    · intro h
      obtain rfl : e=IsingLayout.referenceEdge F := (IsingGrid.end_spin F e).mp (by
        cases b <;> first | exact Or.inl h | exact Or.inr h)
      cases b
      · exact ⟨rfl,rfl⟩
      · have ne := Fin.succ_ne_zero (⟨0,PlanarVerifierReadout.columns_pos F⟩ : Fin (columns F))
        exact (ne (PlanarSpinGrid.Bit.horizontal.inj (Option.some.inj h)).2).elim
    · rintro ⟨h,rfl⟩
      obtain rfl := Sum.inl.inj h
      rfl
  · simp [IsingGaugeGrid.port,readBit,referenceEdge]

theorem reference_incident_iff (F : Formula d) (n : ℕ) (e : IsingGaugeGrid.Edge F) (l : Link n) :
    IsingLayout.Uses (pair F n e l) (.inl (readBit F)) ↔ e=referenceEdge F ∧ l=DecoratedLayout.firstBond n := by
  cases n with
  | zero => cases l; simp [IsingLayout.Uses,pair,literal,Lit.source,signedPort,original,read_port,DecoratedLayout.firstBond]
  | succ n =>
    rcases l with ⟨⟩|k|⟨⟩ <;> simp [IsingLayout.Uses,pair,literal,Lit.source,signedPort,original,hidden,read_port,
      DecoratedLayout.firstBond]

def referenceNeighbor (F : Formula d) : (n : ℕ) → Spin (rows F) (columns F) n
  | 0 => .inl (.inl (.horizontal (PlanarVerifierReadout.refRow F) (⟨0,PlanarVerifierReadout.columns_pos F⟩ : Fin (columns F)).succ))
  | _+1 => .inr (referenceEdge F,0)

theorem reference_pair (F : Formula d) (n : ℕ) :
    pair F n (referenceEdge F) (DecoratedLayout.firstBond n) =
      ⟨.spin (.inl (readBit F)) false,.spin (referenceNeighbor F n) false⟩ := by cases n <;> rfl

end PhysicalPnp.IsingGaugeLayout
