import PhysicalPnp.PlanarSpinGrid
import PhysicalPnp.LocalReferenceSpin
import PhysicalPnp.ReferencePrecision
import Mathlib.Logic.Equiv.Finset

/-! A CNF verifier readout on a finite rectangular nearest-neighbor array. -/

namespace PhysicalPnp.PlanarVerifierReadout

open LocalReferenceSpin

/-- Missing wires in the ordered triple are allowed even for the empty CNF. -/
def slot (F : Formula n) (f : Factor F) (k : Fin 3) : Option (Spin F) :=
  (sites F f)[k.val]?

/-- The far endpoint of the switch path is always distinct from the readout. -/
def padding (F : Formula n) : Spin F := sw F (Fin.last _)

theorem padding_ne_reference (F : Formula n) : padding F ≠ reference F := by
  intro h
  have no := congrArg Fin.val (Sum.inl.inj h)
  simp [Fin.val_last] at no

def truth (F : Formula n) : Factor F → (Fin 3 → Bool) → Bool
  | .switchBond _, a | .wireBond _ _, a => a 0 == a 1
  | .lock _, a => a 0 || !(a 1)
  | .seed _, a => !(a 0)
  | .gate o, a => a 2 == (a 0 || (a 1 == (literal F o).2))
  | .guard _, a => !(a 0) || a 1

theorem truth_at (F : Formula n) (f : Factor F) (s : Spin F → Bool) (missing : Bool) :
    truth F f (fun k => ((slot F f k).map s).getD missing) = check F s f := by
  cases f <;> rfl

theorem truth_padded (F : Formula n) (f : Factor F) (s : Spin F → Bool) :
    truth F f (fun k => s ((slot F f k).getD (padding F))) = check F s f := by
  cases f <;> rfl

/-- Sort the finite sum and dependent-pair indices to give an executable numbering. -/
def spinIndex (F : Formula n) : Spin F ≃ Fin (Fintype.card (Spin F)) := Encodable.fintypeEquivFin

private def factorList (F : Formula n) : List (Factor F) :=
  (List.finRange (n+F.length+1)).map Factor.switchBond ++
  (List.finRange n).flatMap (fun i => (List.finRange (uses F i).length).map (Factor.wireBond i)) ++
  (List.finRange n).map Factor.lock ++
  (List.finRange F.length).map Factor.seed ++
  (allOccurrences F).map Factor.gate ++
  (List.finRange F.length).map Factor.guard

private theorem all_factors (F : Formula n) (f : Factor F) : f ∈ (factorList F).dedup := by
  cases f <;> simp [factorList,allOccurrences]
  exact ⟨_,_,rfl⟩

def factorIndex (F : Formula n) : Factor F ≃ Fin (cap F) :=
  let e := ((List.nodup_dedup (factorList F)).getEquivOfForallMemList _ (all_factors F)).symm
  e.trans (finCongr (by simpa only [cap,Fintype.card_fin] using Fintype.card_congr e.symm))

abbrev Triple := Bool × Bool × Bool

def tripleValues (a : Triple) : Fin 3 → Bool := ![a.1, a.2.1, a.2.2]

@[simp] theorem triple_all (u : Fin 3 → Bool) : tripleValues (u 0,u 1,u 2) = u := by
  funext k
  fin_cases k <;> rfl

abbrev Address (v m : ℕ) := Fin v ⊕ (Fin m × Fin 3 × Fin v) ⊕ (Fin m × Triple)

private def bitAt {v m} (ports : Fin m → Fin 3 → Option (Fin v))
    (gates : Fin m → (Fin 3 → Bool) → Bool) (root : Fin v) : Address v m → Bool
  | .inl i => i == root
  | .inr (.inl (j,k,i)) => ports j k == some i
  | .inr (.inr (j,input)) => gates j (tripleValues input)

private def putNat : ℕ → Word → Word
  | 0, tail => false::tail
  | n+1, tail => true::putNat n tail

private def takeNat : Word → ℕ × Word
  | true::tail => let r := takeNat tail; (r.1+1,r.2)
  | false::tail => (0,tail)
  | [] => (0,[])

@[simp] private theorem take_put (n : ℕ) (tail : Word) : takeNat (putNat n tail) = (n,tail) := by
  induction n <;> simp [putNat,takeNat, *]

@[simp] private theorem put_length (n : ℕ) (tail : Word) : (putNat n tail).length=n+1+tail.length := by
  induction n <;> simp [putNat, *] <;> omega

/-- Unary dimensions, a one-hot reference row, three wire-incidence masks for each
column, and eight truth-table entries for each column. The bit order is fixed. -/
def encode {v m} (ports : Fin m → Fin 3 → Option (Fin v))
    (gates : Fin m → (Fin 3 → Bool) → Bool) (root : Fin v) : Word :=
  putNat v (putNat m ((Encodable.sortedUniv (Address v m)).map (bitAt ports gates root)))

def dimensions (w : Word) : ℕ × ℕ :=
  let first := takeNat w
  (first.1, (takeNat first.2).1)

theorem dimensions_encode {v m} (ports : Fin m → Fin 3 → Option (Fin v))
    (gates : Fin m → (Fin 3 → Bool) → Bool) (root : Fin v) :
    dimensions (encode ports gates root) = (v,m) := by simp [encode,dimensions]

theorem encode_length {v m} (ports : Fin m → Fin 3 → Option (Fin v))
    (gates : Fin m → (Fin 3 → Bool) → Bool) (root : Fin v) :
    (encode ports gates root).length = 2+2*v+9*m+3*v*m := by
  simp [encode,Address,Triple]
  ring

theorem encode_injective {v m} {p p' : Fin m → Fin 3 → Option (Fin v)}
    {g g' : Fin m → (Fin 3 → Bool) → Bool} {r r' : Fin v}
    (same : encode p g r = encode p' g' r') : r=r' ∧ p=p' ∧ g=g' := by
  have payload := congrArg (fun w => (takeNat (takeNat w).2).2) same
  simp only [encode,take_put] at payload
  have h (a : Address v m) := List.map_inj_left.mp payload a (Encodable.mem_sortedUniv a)
  constructor
  · simpa [bitAt] using h (.inl r)
  constructor
  · funext j k
    cases hp : p j k with
    | none =>
      cases hq : p' j k with
      | none => rfl
      | some i => have contra := h (.inr (.inl (j,k,i))); simp [bitAt,hp,hq] at contra
    | some i =>
      have picked := h (.inr (.inl (j,k,i)))
      symm
      simpa [bitAt,hp] using picked
  · funext j u
    simpa [bitAt] using h (.inr (.inr (j,u 0,u 1,u 2)))

abbrev rows (F : Formula n) := Fintype.card (Spin F)
abbrev columns (F : Formula n) := LocalReferenceSpin.cap F

def refRow (F : Formula n) := spinIndex F (reference F)

def problem (F : Formula n) : PlanarSpinGrid.Problem (rows F) (columns F) where
  port j k := (slot F ((factorIndex F).symm j) k).map (spinIndex F)
  gate j := truth F ((factorIndex F).symm j)

def description (F : Formula n) : Word := encode (problem F).port (problem F).gate (refRow F)

theorem gate_correct (F : Formula n) (a : Fin (rows F) → Bool) (j : Fin (columns F)) :
    (problem F).gate j (PlanarSpinGrid.values (problem F) a j) =
      check F (fun i => a (spinIndex F i)) ((factorIndex F).symm j) := by
  let f := (factorIndex F).symm j
  have atPorts : PlanarSpinGrid.values (problem F) a j =
      (fun k => ((slot F f k).map (fun i => a (spinIndex F i))).getD false) := by
    funext k
    change ((slot F f k).map (spinIndex F)).elim false a = _
    cases slot F f k <;> rfl
  rw [atPorts]
  exact truth_at F f _ false

theorem satisfied_iff (F : Formula n) (a : Fin (rows F) → Bool) :
    PlanarSpinGrid.Satisfied (problem F) a ↔ energy F (fun i => a (spinIndex F i))=0 := by
  rw [energy_zero]
  constructor
  · intro yes f
    have valid := yes (factorIndex F f)
    rw [gate_correct] at valid
    simpa using valid
  · intro yes j
    rw [gate_correct]
    exact yes _

private def logicalEquiv (F : Formula n) (b : Bool) :
    {a : Fin (rows F) → Bool // a (refRow F)=b ∧ PlanarSpinGrid.Satisfied (problem F) a} ≃
      GroundAt F b where
  toFun a := ⟨fun i => a.val (spinIndex F i),(satisfied_iff F a.val).mp a.property.2,a.property.1⟩
  invFun s := ⟨fun i => s.val ((spinIndex F).symm i),by
    constructor
    · simpa only [refRow,Equiv.symm_apply_apply] using s.property.2
    · rw [satisfied_iff]
      simpa only [Equiv.symm_apply_apply] using s.property.1⟩
  left_inv a := Subtype.ext (funext fun i => congrArg a.val ((spinIndex F).apply_symm_apply i))
  right_inv s := Subtype.ext (funext fun i => congrArg s.val ((spinIndex F).symm_apply_apply i))

abbrev cost (F : Formula n) (b : Bool) := PlanarSpinGrid.sectorCost (problem F) (refRow F) b
abbrev GridGround (F : Formula n) (b : Bool) :=
  {a : PlanarSpinGrid.Sector (refRow F) (columns F) b // cost F b a=0}

def groundEquiv (F : Formula n) (b : Bool) : GridGround F b ≃ GroundAt F b :=
  (PlanarSpinGrid.sectorGroundEquiv (problem F) (refRow F) b).trans (logicalEquiv F b)

theorem off_count (F : Formula n) : Fintype.card (GridGround F false) = 1 :=
  (Fintype.card_congr (groundEquiv F false)).trans (ground_false F)

theorem on_count (F : Formula n) : Fintype.card (GridGround F true) = Fintype.card (ParsimoniousCNF.Models F) :=
  (Fintype.card_congr (groundEquiv F true)).trans (ground_true F)

theorem columns_pos (F : Formula n) : 0<columns F := by rw [columns,factor_count]; omega

theorem end_spin (F : Formula n) (f : PlanarSpinGrid.Term (rows F) (columns F)) :
    .horizontal (refRow F) 0 ∈ PlanarSpinGrid.support (problem F) f ↔
    f=.horizontal (refRow F) ⟨0,columns_pos F⟩ :=
  PlanarSpinGrid.boundary_incident_iff _ _ _ _

def maxEnergy (F : Formula n) := PlanarSpinGrid.cap (rows F) (columns F)

def population (F : Formula n) (w k : ℕ) := ReferenceReadout.occupancy (cost F false) (cost F true)
  (HotReadout.fugacity (HotReadout.radix w k (maxEnergy F)))

def read (F : Formula n) (w k : ℕ) :=
  ReferenceReadout.decode (HotReadout.radix w k (maxEnergy F)-1) (ReferenceReadout.odds (population F w k))

private theorem radix_gt (w k C : ℕ) : 1<HotReadout.radix w k C := by
  unfold HotReadout.radix
  apply one_lt_pow₀ (by decide)
  unfold HotReadout.bits
  omega

theorem count (F : Formula n) (w k : ℕ) :
    read F w k = Fintype.card (ParsimoniousCNF.Models F) % (HotReadout.radix w k (maxEnergy F)-1) := by
  have h := ReferenceReadout.read_sectors (cost F false) (cost F true) (radix_gt w k (maxEnergy F))
    (PlanarSpinGrid.sectorCost_le _ _ _) (PlanarSpinGrid.sectorCost_le _ _ _) (off_count F)
  calc
    read F w k = Fintype.card (GridGround F true) % (HotReadout.radix w k (maxEnergy F)-1) := h
    _ = _ := congrArg (fun z : ℕ => z % (HotReadout.radix w k (maxEnergy F)-1)) (on_count F)

theorem verifier_count (V : Machine) (x : Word) (w t k : ℕ) (total : Thermal.TotalAt V x w t) :
    read (ParsimoniousCNF.verifierCNF V x w t) w k = Fintype.card (Thermal.AcceptingCertificates V x w t) := by
  rw [count,ParsimoniousCNF.model_count V x w t total,Nat.mod_eq_of_lt]
  have le := Fintype.card_subtype_le
    (fun c : Thermal.Certificate w => (V.run (V.initial x (Thermal.word c)) t).control=.halt true)
  have size := Thermal.certificate_count w
  have large := HotReadout.radix_large w k (maxEnergy (ParsimoniousCNF.verifierCNF V x w t))
  change Fintype.card (Thermal.AcceptingCertificates V x w t) ≤ _ at le
  omega

def language (V : Machine) (s p : Polynomial ℕ) (k : ℕ) : Language := fun x =>
  let w := s.eval x.length
  decide (0<read (ParsimoniousCNF.verifierCNF V x w (p.eval x.length)) w k)

theorem p_equals_np_iff_planar (k : ℕ) : PEqualsNP ↔
    ∀ (V : Machine) (s p : Polynomial ℕ),
      (∀ x, Thermal.TotalAt V x (s.eval x.length) (p.eval x.length)) → InP (language V s p k) := by
  have same (V : Machine) (s p : Polynomial ℕ)
      (total : ∀ x, Thermal.TotalAt V x (s.eval x.length) (p.eval x.length)) :
      language V s p k = ReferenceReadout.language V s p k := by
    funext x
    simp only [language,ReferenceReadout.language,verifier_count V x _ _ k (total x),
      ReferenceReadout.verifier_count V x _ _ k (total x)]
  rw [ReferenceReadout.p_equals_np_iff_reference k]
  exact ⟨fun h V s p t => (same V s p t).symm ▸ h V s p t,
    fun h V s p t => (same V s p t) ▸ h V s p t⟩

def cells (F : Formula n) := (rows F+1)*(columns F+1)

def sourceSize (F : Formula n) := n+F.length+literalCount F+1

theorem area_bound (F : Formula n) : cells F ≤ 9*(sourceSize F)^2 := by
  have a : rows F+1≤3*sourceSize F := by rw [rows,spin_count]; unfold sourceSize; omega
  have b : columns F+1≤3*sourceSize F := by rw [columns,factor_count]; unfold sourceSize; omega
  exact (Nat.mul_le_mul a b).trans_eq (by ring)

theorem terms_bound (F : Formula n) : maxEnergy F ≤ 4*cells F := by
  unfold maxEnergy PlanarSpinGrid.cap cells
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.le_succ _)

theorem description_bound (F : Formula n) : (description F).length ≤ 9*cells F := by
  rw [description,encode_length]
  unfold cells
  generalize rows F=v
  generalize columns F=m
  rw [show (9*((v+1)*(m+1)))=9+9*v+9*m+9*v*m by ring]
  simp only [Nat.mul_assoc]
  omega

/-- A single polynomial pays for sites, local interactions, state bits, and
the complete finite grid description produced from the raw verifier input. -/
noncomputable def resourcePolynomial (V : Machine) (s p : Polynomial ℕ) :=
  let d := p+p+1
  let z := HistoryCNF.variablePolynomial (HistoryCNF.siteCount V) s d
  let r := ParsimoniousCNF.recordPolynomial (HistoryCNF.siteCount V) s d
  81*(z+2*r+1)^2

theorem verifier_resources (V : Machine) (s p : Polynomial ℕ) (x : Word) :
    let F := ParsimoniousCNF.verifierCNF V x (s.eval x.length) (p.eval x.length)
    let lim := (resourcePolynomial V s p).eval x.length
    Fintype.card (PlanarSpinGrid.Site (rows F) (columns F)) ≤ lim ∧
    Fintype.card (PlanarSpinGrid.Term (rows F) (columns F)) ≤ lim ∧
    Fintype.card (PlanarSpinGrid.Bit (rows F) (columns F)) ≤ lim ∧
    (description F).length ≤ lim := by
  let F := ParsimoniousCNF.verifierCNF V x (s.eval x.length) (p.eval x.length)
  let d := p+p+1
  let z := HistoryCNF.variablePolynomial (HistoryCNF.siteCount V) s d
  let r := ParsimoniousCNF.recordPolynomial (HistoryCNF.siteCount V) s d
  have bounds := ParsimoniousCNF.polynomial_size V.device (HistoryCNF.siteIndex V) x s d
  dsimp only at bounds
  have time : d.eval x.length = p.eval x.length+p.eval x.length+1 := by simp [d]
  rw [time] at bounds
  have records : F.length ≤ r.eval x.length ∧ literalCount F ≤ r.eval x.length :=
    ⟨bounds.1,bounds.2.1⟩
  have numVars : HistoryCNF.variableCount (HistoryCNF.siteCount V) (s.eval x.length)
      (p.eval x.length+p.eval x.length+1) = z.eval x.length := by
    simp [z,d,HistoryCNF.variablePolynomial,HistoryCNF.variableCount]
  have size : sourceSize F ≤ z.eval x.length+2*r.eval x.length+1 := by
    unfold sourceSize
    omega
  have square := Nat.pow_le_pow_left size 2
  have space := area_bound F
  have terms := terms_bound F
  have out := description_bound F
  have bits := PlanarSpinGrid.bit_bound (rows F) (columns F)
  change Fintype.card (PlanarSpinGrid.Bit (rows F) (columns F)) ≤ 4*cells F at bits
  have lim : (resourcePolynomial V s p).eval x.length = 81*(z.eval x.length+2*r.eval x.length+1)^2 := by
    simp [resourcePolynomial,z,r,d]
  change _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _ ∧ (description F).length ≤ _
  rw [PlanarSpinGrid.grid_area,PlanarSpinGrid.term_count,lim]
  change cells F ≤ _ ∧ maxEnergy F ≤ _ ∧
    Fintype.card (PlanarSpinGrid.Bit (rows F) (columns F)) ≤ _ ∧ (description F).length ≤ _
  omega

theorem population_band (F : Formula n) (w k : ℕ) :
    population F w k ∈ Set.Icc (1/3:ℚ) (2/3) :=
  ReferenceReadout.occupancy_band (cost F false) (cost F true)
    (PlanarSpinGrid.sectorCost_le _ _ _) (PlanarSpinGrid.sectorCost_le _ _ _)
    (PlanarSpinGrid.sector_sizes (refRow F) (columns F)) w k

def splitSectors (i : Fin v) (m : ℕ) :
    (Σ b : Bool, PlanarSpinGrid.Sector i m b) ≃ PlanarSpinGrid.State v m where
  toFun s := s.2.val
  invFun s := ⟨s (.horizontal i 0),s,rfl⟩
  left_inv := by rintro ⟨b,s,h⟩; subst b; rfl
  right_inv _ := rfl

private theorem sector_sum (i : Fin v) (m : ℕ) :
    Fintype.card (PlanarSpinGrid.Sector i m false)+Fintype.card (PlanarSpinGrid.Sector i m true) =
    2^Fintype.card (PlanarSpinGrid.Bit v m) := by
  have h := Fintype.card_congr (splitSectors i m)
  simp only [Fintype.card_sigma,Fintype.sum_bool,PlanarSpinGrid.State,Fintype.card_fun,Fintype.card_bool] at h
  exact (Nat.add_comm _ _).trans h

def recordBits (F : Formula n) (w k : ℕ) := Fintype.card (PlanarSpinGrid.Bit (rows F) (columns F)) +
  HotReadout.bits w k (maxEnergy F)*maxEnergy F

theorem denominator_bound (F : Formula n) (w k : ℕ) : (population F w k).den ≤ 2^recordBits F w k := by
  have h := ReferencePrecision.denominator (cost F false) (cost F true) (radix_gt w k (maxEnergy F))
    (PlanarSpinGrid.sectorCost_le _ _ _) (PlanarSpinGrid.sectorCost_le _ _ _)
  simpa only [population,sector_sum,HotReadout.radix,← pow_mul,← pow_add,recordBits] using h

noncomputable def precisionPolynomial (V : Machine) (s p : Polynomial ℕ) (k : ℕ) :=
  let a := resourcePolynomial V s p
  a+(s+Polynomial.C k+a+2)*a

theorem verifier_recordBits (V : Machine) (s p : Polynomial ℕ) (k : ℕ) (x : Word) :
    let w := s.eval x.length
    let F := ParsimoniousCNF.verifierCNF V x w (p.eval x.length)
    recordBits F w k ≤ (precisionPolynomial V s p k).eval x.length := by
  let w := s.eval x.length
  let F := ParsimoniousCNF.verifierCNF V x w (p.eval x.length)
  let a := (resourcePolynomial V s p).eval x.length
  have limits := verifier_resources V s p x
  have q : Fintype.card (PlanarSpinGrid.Bit (rows F) (columns F)) ≤ a := limits.2.2.1
  have c : maxEnergy F ≤ a := (PlanarSpinGrid.term_count (rows F) (columns F)).symm.le.trans limits.2.1
  have e : HotReadout.bits w k (maxEnergy F) ≤ w+k+a+2 := by unfold HotReadout.bits; omega
  have bitCost := Nat.add_le_add q (Nat.mul_le_mul e c)
  simpa only [recordBits,precisionPolynomial,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_ofNat,w,a] using bitCost

theorem verifier_precision (V : Machine) (s p : Polynomial ℕ) (k : ℕ) (x : Word) :
    let w := s.eval x.length
    let F := ParsimoniousCNF.verifierCNF V x w (p.eval x.length)
    (population F w k).den ≤ 2^(precisionPolynomial V s p k).eval x.length :=
  (denominator_bound _ _ _).trans (Nat.pow_le_pow_right (by decide) (verifier_recordBits V s p k x))

theorem empty_control :
    let F := ([] : Formula 0)
    (rows F,columns F,cells F,maxEnergy F,(description F).length) = (2,1,6,12,21) ∧
    Fintype.card (GridGround F false)=1 ∧ read F 0 0=1 := by
  let F := ([] : Formula 0)
  have dims : rows F=2 ∧ columns F=1 :=
    ⟨(spin_count F).trans (by decide),(factor_count F).trans (by decide)⟩
  have coords : (rows F,columns F,cells F,maxEnergy F,(description F).length)=(2,1,6,12,21) := by
    simp [cells,maxEnergy,PlanarSpinGrid.cap,description,encode_length,dims.1,dims.2]
  have one : Fintype.card (ParsimoniousCNF.Models F)=1 := by decide
  refine ⟨coords,off_count F,?_⟩
  change read F 0 0=1
  rw [count,one]
  exact Nat.mod_eq_of_lt ((by decide : 1 < 2^(0+1)).trans_le (HotReadout.radix_large 0 0 _))

end PhysicalPnp.PlanarVerifierReadout
