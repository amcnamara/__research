import PhysicalPnp.IsingLayout

/-! Replace every external field by a local signed pair with an unfixed gauge spin.
A rectangular nearest-neighbor ferromagnet aligns the gauges at the frustration floor. -/
namespace PhysicalPnp.IsingGaugeGrid

open LocalReferenceSpin (Formula)
open PlanarVerifierReadout (rows columns problem cells)
open IsingGates (Lit Bond)
open scoped BigOperators

abbrev Site (F : Formula d) := PlanarSpinGrid.Site (rows F) (columns F)
abbrev Vertex (F : Formula d) := IsingGrid.Bit F ⊕ Site F
abbrev State (F : Formula d) := Vertex F → Bool
abbrev Tie (F : Formula d) := (Fin (rows F+1) × Fin (columns F)) ⊕ (Fin (rows F) × Fin (columns F+1))
abbrev Edge (F : Formula d) := IsingGrid.Edge F ⊕ Tie F

def origin (F : Formula d) : Site F := (0,0)

def atTie (F : Formula d) (t : Tie F) (side : Bool) : Site F := match t with
  | .inl (r,j) => (r, if side then j.succ else j.castSucc)
  | .inr (i,c) => (if side then i.succ else i.castSucc,c)

def location (F : Formula d) : Vertex F → Site F
  | .inl v => PlanarSpinGrid.loc v
  | .inr p => p

def convert (F : Formula d) (p : Site F) : Lit (IsingGrid.Bit F) → Vertex F × Bool
  | .const b => (.inr p,b)
  | .spin v neg => (.inl v,neg)

def port (F : Formula d) (e : Edge F) (side : Bool) : Vertex F × Bool := match e with
  | .inl old => convert F (IsingLayout.terminal (problem F) old.1 side) (IsingGrid.endpoint F old side)
  | .inr t => (.inr (atTie F t side),false)

def endpoint (F : Formula d) (e : Edge F) (side : Bool) : Lit (Vertex F) :=
  .spin (port F e side).1 (port F e side).2

def bond (F : Formula d) (e : Edge F) : Bond (Vertex F) := ⟨endpoint F e false,endpoint F e true⟩

theorem endpoints_variable (F : Formula d) (e : Edge F) (side : Bool) :
    ((bond F e).endpoint side).source=some (port F e side).1 := by cases side <;> rfl

theorem old_port_at (F : Formula d) (e : IsingGrid.Edge F) (side : Bool) :
    location F (port F (.inl e) side).1 = IsingLayout.terminal (problem F) e.1 side := by
  cases h : IsingGrid.endpoint F e side with
  | const b => simp [port,convert,location,h]
  | spin v neg =>
    have atSite := IsingLayout.verifier_ends F e side v (by change (IsingGrid.endpoint F e side).source=some v; simp [h,Lit.source])
    simpa [port,h,convert,location] using atSite

theorem tie_port_at (F : Formula d) (t : Tie F) (side : Bool) :
    location F (port F (.inr t) side).1=atTie F t side := rfl

theorem bond_near (F : Formula d) (e : Edge F) : PlanarSpinGrid.near (location F (port F e false).1)
    (location F (port F e true).1) := by
  rcases e with ⟨t,k⟩|t
  · rw [old_port_at,old_port_at]
    cases t <;> simp [IsingLayout.terminal,IsingLayout.anchor,DecoratedLayout.anchor,PlanarSpinGrid.near,Nat.dist]
  · rcases t with ⟨r,j⟩|⟨i,c⟩ <;> simp [tie_port_at,atTie,PlanarSpinGrid.near,Nat.dist]

def data (F : Formula d) (s : State F) (v : IsingGrid.Bit F) := s (.inl v)
def gauge (F : Formula d) (s : State F) (p : Site F) := s (.inr p)

def flipBit (b x : Bool) := if b then !x else x

def decoded (F : Formula d) (s : State F) (g : Bool) (v : IsingGrid.Bit F) := flipBit g (data F s v)

def relative (F : Formula d) (s : State F) := decoded F s (gauge F s (origin F))

def relativeRead (F : Formula d) (s : State F) := relative F s (IsingGrid.readBit F)

def frame (F : Formula d) (pin : Bool) (u : IsingGrid.State F) : State F
  | .inl v => flipBit pin (u v)
  | .inr _ => pin

@[simp] theorem relative_frame (F : Formula d) (pin : Bool) (u : IsingGrid.State F) :
    relative F (frame F pin u)=u := by
  funext v; cases pin <;> simp [relative,decoded,gauge,data,frame,flipBit]

private theorem literal_frame (F : Formula d) (s : State F) (p : Site F) (b : Bool) (hp : gauge F s p=b)
    (l : Lit (IsingGrid.Bit F)) :
    (Lit.spin (convert F p l).1 (convert F p l).2).eval s = flipBit b (l.eval (decoded F s b)) := by
  change s (.inr p)=b at hp
  cases l with
  | const val => cases val <;> cases b <;> simp_all [convert,flipBit]
  | spin v neg => cases neg <;> cases b <;> simp [convert,decoded,data,flipBit]

private theorem old_cost (F : Formula d) (s : State F) (e : IsingGrid.Edge F) (b : Bool)
    (l : gauge F s (IsingLayout.terminal (problem F) e.1 false)=b)
    (r : gauge F s (IsingLayout.terminal (problem F) e.1 true)=b) :
    (bond F (.inl e)).cost s=(IsingGrid.bond F e).cost (decoded F s b) := by
  have left := literal_frame F s _ b l (IsingGrid.endpoint F e false)
  have right := literal_frame F s _ b r (IsingGrid.endpoint F e true)
  have invariant : ∀ k x y : Bool, HotChain.mismatch (flipBit k x) (flipBit k y)=HotChain.mismatch x y := by decide
  change HotChain.mismatch ((endpoint F (.inl e) false).eval s) ((endpoint F (.inl e) true).eval s) =
    HotChain.mismatch ((IsingGrid.endpoint F e false).eval _) ((IsingGrid.endpoint F e true).eval _)
  exact (congrArg₂ HotChain.mismatch left right).trans (invariant ..)

def energy (F : Formula d) (s : State F) := ∑ e : Edge F, (bond F e).cost s

def tieEnergy (F : Formula d) (s : State F) := ∑ t : Tie F,(bond F (.inr t)).cost s

theorem tie_energy_zero (F : Formula d) (s : State F) :
    tieEnergy F s=0 ↔ ∀ p, gauge F s p=gauge F s (origin F) := by
  have mismatchZero : ∀ a b : Bool, HotChain.mismatch a b=0 ↔ a=b := by decide
  have term (t : Tie F) : (bond F (.inr t)).cost s=0 ↔ gauge F s (atTie F t false)=gauge F s (atTie F t true) :=
    mismatchZero _ _
  simp only [tieEnergy,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),Finset.mem_univ,true_implies,term]
  constructor
  · intro equal p
    have line {n : ℕ} (u : Fin (n+1) → Bool)
        (next : ∀ i : Fin n,u i.castSucc=u i.succ) (v : Fin (n+1)) : u v=u 0 := by
      induction v using Fin.induction with
      | zero => rfl
      | succ i ih => exact (next i).symm.trans ih
    obtain ⟨r,c⟩ := p
    exact (line (fun j => gauge F s (r,j)) (fun j => equal (.inl (r,j))) c).trans
      (line (fun i => gauge F s (i,0)) (fun i => equal (.inr (i,0))) r)
  · intro uniform t
    exact (uniform _).trans (uniform _).symm

/-- Every gate row remains frustrated at an arbitrary gauge configuration. Its
nine slots all use the same top-cell gauge, so its integer floor is unconditional. -/
private theorem term_floor (F : Formula d) (s : State F) (t : IsingGrid.Term F) :
    (IsingGrid.rule F t).offset ≤ ∑ k : Fin 9,(bond F (.inl (t,k))).cost s := by
  cases t with
  | horizontal i j | vertical i j k => exact Nat.zero_le _
  | bind j k => cases h : (problem F).port j k <;> simp [IsingGrid.rule,h,IsingGates.Rule.offset]
  | gate j =>
    let b := gauge F s (0,j.succ)
    have convertCost (k : Fin 9) := old_cost F s ((PlanarSpinGrid.Term.gate j),k) b rfl rfl
    simp_rw [convertCost]
    change (IsingGrid.rule F (.gate j)).offset ≤ ∑ k, ((IsingGrid.rule F (.gate j)).bond k).cost (decoded F s b)
    rw [IsingGates.rule_energy]
    omega

theorem floor_plus_ties (F : Formula d) (s : State F) :
    IsingGrid.offset F + tieEnergy F s ≤ energy F s := by
  rw [energy,Fintype.sum_sum_type,Fintype.sum_prod_type]
  exact Nat.add_le_add_right (Finset.sum_le_sum (s := Finset.univ) (fun t _ => term_floor F s t)) _

theorem offset_le (F : Formula d) (s : State F) : IsingGrid.offset F ≤ energy F s :=
  (Nat.le_add_right _ _).trans (floor_plus_ties F s)

theorem uniform_energy (F : Formula d) (s : State F) (uniform : ∀p,gauge F s p=gauge F s (origin F)) :
    energy F s=IsingGrid.energy F (relative F s) := by
  have zero := (tie_energy_zero F s).mpr uniform
  rw [energy,Fintype.sum_sum_type]
  change (∑ e : IsingGrid.Edge F,(bond F (.inl e)).cost s)+tieEnergy F s=_
  rw [zero,Nat.add_zero]
  exact Finset.sum_congr rfl (fun e _ => old_cost F s e _ (uniform _) (uniform _))

theorem at_offset_iff (F : Formula d) (s : State F) :
    energy F s=IsingGrid.offset F ↔
    (∀p,gauge F s p=gauge F s (origin F)) ∧ IsingGrid.energy F (relative F s)=IsingGrid.offset F := by
  constructor
  · intro h
    have lo := floor_plus_ties F s
    have uniform := (tie_energy_zero F s).mp (show tieEnergy F s=0 by omega)
    exact ⟨uniform,(uniform_energy F s uniform).symm.trans h⟩
  · rintro ⟨u,h⟩
    exact (uniform_energy F s u).trans h

abbrev Ground (F : Formula d) (pin read : Bool) :=
  {s : State F // gauge F s (origin F)=pin ∧ relativeRead F s=read ∧ energy F s=IsingGrid.offset F}

def groundEquiv (F : Formula d) (pin b : Bool) : Ground F pin b ≃ IsingGrid.Ground F b where
  toFun s := ⟨⟨relative F s.val,s.property.2.1⟩,((at_offset_iff F _).mp s.property.2.2).2⟩
  invFun u := ⟨frame F pin u.val.val,rfl,by simpa [relativeRead] using u.val.property,by
    apply (at_offset_iff F _).mpr
    exact ⟨fun _ => rfl,by simpa using u.property⟩⟩
  left_inv s := by
    apply Subtype.ext
    funext v
    cases v with
    | inr p => exact s.property.1.symm.trans (((at_offset_iff F _).mp s.property.2.2).1 p).symm
    | inl v =>
      change flipBit pin (flipBit (gauge F s.val (origin F)) (s.val (.inl v))) = _
      rw [s.property.1]
      cases pin <;> simp [flipBit]
  right_inv u := Subtype.ext (Subtype.ext (relative_frame F pin u.val.val))

def pinned_ground_equiv (F : Formula d) (b : Bool) : Ground F false b ≃ IsingGrid.Ground F b :=
  groundEquiv F false b

theorem off_count (F : Formula d) : Fintype.card (Ground F false false)=1 :=
  (Fintype.card_congr (groundEquiv F false false)).trans (IsingGrid.off_count F)

theorem on_count (F : Formula d) : Fintype.card (Ground F false true)=Fintype.card (ParsimoniousCNF.Models F) :=
  (Fintype.card_congr (groundEquiv F false true)).trans (IsingGrid.on_count F)

theorem verifier_ground (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) :
    Fintype.card (Ground (ParsimoniousCNF.verifierCNF V x w t) false true)=
      Fintype.card (Thermal.AcceptingCertificates V x w t) :=
  (on_count _).trans (ParsimoniousCNF.model_count V x w t total)

theorem edge_count (F : Formula d) : Fintype.card (Edge F) =
    9*PlanarVerifierReadout.maxEnergy F + (rows F+1)*columns F + rows F*(columns F+1) := by
  change Fintype.card (IsingGrid.Edge F ⊕ Tie F)=_
  rw [Fintype.card_sum,IsingGrid.edge_count]
  simp [Tie,Nat.add_assoc]

theorem vertex_bound (F : Formula d) : Fintype.card (Vertex F) ≤ 5*cells F := by
  have bits := PlanarSpinGrid.bit_bound (rows F) (columns F)
  change Fintype.card (IsingGrid.Bit F ⊕ Site F) ≤ _
  rw [Fintype.card_sum,PlanarSpinGrid.grid_area]
  change Fintype.card (PlanarSpinGrid.Bit (rows F) (columns F))+cells F ≤ 5*cells F
  change Fintype.card (PlanarSpinGrid.Bit (rows F) (columns F)) ≤ 4*cells F at bits
  omega

def referenceSite (F : Formula d) : Site F := PlanarSpinGrid.loc (IsingGrid.readBit F)

def readAt (F : Formula d) (p : Site F) (s : State F) := decoded F s (gauge F s p) (IsingGrid.readBit F)

abbrev GroundAt (F : Formula d) (p : Site F) (pin read : Bool) :=
  {s : State F // gauge F s p=pin ∧ readAt F p s=read ∧ energy F s=IsingGrid.offset F}

def groundAtEquiv (F : Formula d) (p : Site F) (pin b : Bool) : GroundAt F p pin b ≃ Ground F pin b :=
  Equiv.subtypeEquivRight fun s => by
    constructor <;> rintro ⟨g,read,floor⟩
    · have same := ((at_offset_iff F s).mp floor).1 p
      exact ⟨same.symm.trans g,by simpa only [readAt,relativeRead,relative,same] using read,floor⟩
    · have same := ((at_offset_iff F s).mp floor).1 p
      exact ⟨same.trans g,by simpa only [readAt,relativeRead,relative,same] using read,floor⟩

/-- Pinning the gauge in the readout's own cell leaves the same counted ground states. -/
def local_ground_equiv (F : Formula d) (pin b : Bool) :
    GroundAt F (referenceSite F) pin b ≃ IsingGrid.Ground F b :=
  (groundAtEquiv F (referenceSite F) pin b).trans (groundEquiv F pin b)

theorem read_ports_colocated (F : Formula d) :
    location F (.inl (IsingGrid.readBit F))=location F (.inr (referenceSite F)) := rfl

private theorem convert_data_iff (F : Formula d) (p : Site F) (l : Lit (IsingGrid.Bit F)) (v : IsingGrid.Bit F) :
    (convert F p l).1=Sum.inl v ↔ l.source=some v := by cases l <;> simp [convert,Lit.source]

theorem read_incident_iff (F : Formula d) (e : Edge F) :
    ((port F e false).1=Sum.inl (IsingGrid.readBit F) ∨ (port F e true).1=Sum.inl (IsingGrid.readBit F)) ↔
    e=Sum.inl (IsingLayout.referenceEdge F) := by
  cases e with
  | inl e =>
    simp only [port,convert_data_iff,Sum.inl.injEq]
    exact IsingGrid.end_spin F e
  | inr t => simp [port]

theorem tie_bound (F : Formula d) : Fintype.card (Tie F) ≤ 2*cells F := by
  have h := Nat.mul_le_mul_left (rows F+1) (Nat.le_succ (columns F))
  have v := Nat.mul_le_mul_right (columns F+1) (Nat.le_succ (rows F))
  change (rows F+1)*columns F ≤ cells F at h
  change rows F*(columns F+1) ≤ cells F at v
  calc
    _ = (rows F+1)*columns F + rows F*(columns F+1) := by simp [Tie]
    _ ≤ cells F+cells F := Nat.add_le_add h v
    _ = _ := by omega

theorem verifier_resources (V : Machine) (s p : Polynomial ℕ) (x : Word) :
    let F := ParsimoniousCNF.verifierCNF V x (s.eval x.length) (p.eval x.length)
    let budget := (PlanarVerifierReadout.resourcePolynomial V s p).eval x.length
    Fintype.card (Vertex F) ≤ 5*budget ∧ Fintype.card (Edge F) ≤ 11*budget := by
  let F := ParsimoniousCNF.verifierCNF V x (s.eval x.length) (p.eval x.length)
  let budget := (PlanarVerifierReadout.resourcePolynomial V s p).eval x.length
  have old := PlanarVerifierReadout.verifier_resources V s p x
  have area : cells F≤budget := (PlanarSpinGrid.grid_area (rows F) (columns F)).symm.le.trans old.1
  have edge : Fintype.card (IsingGrid.Edge F) ≤ 9*budget := IsingGrid.verifier_edges V s p x
  have pins := tie_bound F
  have vars := vertex_bound F
  change Fintype.card (Vertex F)≤5*budget ∧ Fintype.card (IsingGrid.Edge F ⊕ Tie F)≤11*budget
  constructor
  · exact vars.trans (Nat.mul_le_mul_left 5 area)
  · rw [Fintype.card_sum]
    exact (Nat.add_le_add edge (pins.trans (Nat.mul_le_mul_left 2 area))).trans_eq (by omega)

private def channel (F : Formula d) : Vertex F → Option (Fin 3)
  | .inl (.vertical _ _ k) => some k
  | _ => none
set_option maxHeartbeats 2000000 in
theorem loop_sign (F : Formula d) (e : Edge F) (same : (port F e false).1=(port F e true).1) :
    (port F e false).2=(port F e true).2 := by
  have f3 : ¬ (3:Fin 6).val < 3 := by decide
  have f4 : ¬ (4:Fin 6).val < 3 := by decide
  have f5 : ¬ (5:Fin 6).val < 3 := by decide
  rcases e with ⟨t,k⟩|t
  · cases t with
    | horizontal i j =>
      by_cases h : k=0 <;> simp [port,IsingGrid.endpoint,IsingGrid.horizontal_bond,h,IsingGates.idle,Bond.endpoint,convert]
    | vertical i j p =>
      by_cases h : k=0 <;> simp [port,IsingGrid.endpoint,IsingGrid.vertical_bond,h,IsingGates.idle,Bond.endpoint,convert]
    | bind j q =>
      by_cases h : k=0 <;> cases v : (problem F).port j q <;>
        simp [port,IsingGrid.endpoint,IsingGrid.bond,IsingGrid.rule,IsingGates.Rule.bond,v,h,IsingGates.idle,Bond.endpoint,convert]
    | gate j =>
      have col := congrArg (channel F) same
      clear same
      simp only [port,IsingGrid.endpoint,IsingGrid.bond,IsingGrid.rule,Bond.endpoint,Bool.false_eq_true,if_false,if_true] at col ⊢
      generalize (PlanarVerifierReadout.factorIndex F).symm j = f at col ⊢
      cases f with
      | gate o =>
        cases h : (LocalReferenceSpin.literal F o).2 <;> fin_cases k <;>
          simp_all [IsingGrid.gateRule,IsingGrid.agrees,IsingGates.Rule.bond,IsingGates.triangle,IsingGates.triple,Fin.append,Fin.addCases,convert,Lit.flip,IsingGates.idle,channel,f3,f4,f5] <;>
          simp_all only [dif_neg (by decide : ¬ (3:Fin 6).val<3),dif_neg (by decide : ¬ (4:Fin 6).val<3),dif_neg (by decide : ¬ (5:Fin 6).val<3)] <;> simp_all [channel]
      | _ =>
        fin_cases k <;> simp_all [IsingGrid.gateRule,IsingGates.Rule.bond,IsingGates.triangle,IsingGates.triple,Fin.append,Fin.addCases,convert,Lit.flip,IsingGates.idle,channel,f3,f4,f5]
  · rfl
/-- Removing self loops leaves an interaction list in which both endpoints are
distinct dynamical spins. Every removed term has identically zero energy. -/
abbrev ActiveEdge (F : Formula d) := {e : Edge F // (port F e false).1 ≠ (port F e true).1}

theorem active_energy (F : Formula d) (s : State F) :
    energy F s=∑ e : ActiveEdge F,(bond F e.val).cost s := by
  let different := fun e : Edge F => (port F e false).1 ≠ (port F e true).1
  have zero (e : {e : Edge F // ¬ different e}) : (bond F e.val).cost s=0 := by
    have same : (port F e.val false).1=(port F e.val true).1 := not_ne_iff.mp e.property
    have pair : port F e.val false=port F e.val true := Prod.ext same (loop_sign F e.val same)
    simp [bond,Bond.cost,endpoint,pair,HotChain.mismatch]
  rw [energy,← Fintype.sum_subtype_add_sum_subtype different (fun e => (bond F e).cost s)]
  simp only [zero,Finset.sum_const_zero,Nat.add_zero]
  rfl

end PhysicalPnp.IsingGaugeGrid
