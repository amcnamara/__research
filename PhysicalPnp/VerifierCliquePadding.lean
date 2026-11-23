import PhysicalPnp.FerromagneticClique
import PhysicalPnp.IsingImprovementRadius
import PhysicalPnp.SignedCutQuotient

/-! Attach a ferromagnetic clique to each end of the selector bond. Every
original verifier assignment lifts with the same energy, and the physical
network still uses the two-track list compiler with unit interactions. -/

namespace PhysicalPnp.VerifierCliquePadding

open LocalReferenceSpin (Formula)
open IsingListPatch (Source)
open IsingImprovementRadius (selectorVertex)

abbrev Sites (F : Formula d) (k : ℕ) := IsingGaugeGrid.Vertex F ⊕ (Bool × Fin (2*k))
abbrev Edges (F : Formula d) (k : ℕ) := Fin (IsingSelectorRecords.m F) ⊕ (Bool × Fin (2*k+1) × Fin (2*k+1))
def nv (F : Formula d) (k : ℕ) := IsingSelectorRecords.n F + 2*(2*k)
def ne (F : Formula d) (k : ℕ) := IsingSelectorRecords.m F + 2*((2*k+1)*(2*k+1))

def labels (F : Formula d) (k : ℕ) : Sites F k ≃ Fin (nv F k) :=
  let copies := (finTwoEquiv.symm.prodCongr (Equiv.refl _)).trans finProdFinEquiv
  ((IsingSelectorRecords.vertex F).sumCongr copies).trans finSumFinEquiv

def edgeLabels (F : Formula d) (k : ℕ) : Edges F k ≃ Fin (ne F k) :=
  let pairs := (finTwoEquiv.symm.prodCongr finProdFinEquiv).trans finProdFinEquiv
  ((Equiv.refl _).sumCongr pairs).trans finSumFinEquiv

def group (F : Formula d) (k : ℕ) (side : Bool) : Fin (2*k+1) → Sites F k :=
  Fin.cases (.inl (selectorVertex F side)) (fun j => .inr (side,j))

theorem group_injective (F : Formula d) (k : ℕ) (side : Bool) : Function.Injective (group F k side) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [group]

def endpoint (F : Formula d) (k : ℕ) (side : Bool) : Edges F k → Sites F k
  | .inl e => .inl ((IsingSelectorRecords.vertex F).symm (IsingSelectorRecords.endpoint F e side))
  | .inr (which,i,j) => group F k which (if side then j else i)

def sign (F : Formula d) (k : ℕ) : Edges F k → Bool
  | .inl e => IsingSelectorRecords.negative F e
  | .inr _ => false

def network (F : Formula d) (k : ℕ) : Source (nv F k) (ne F k) :=
  IsingListPatch.ofNumbering (labels F k) (edgeLabels F k) (endpoint F k false) (endpoint F k true) (sign F k)

def logical (F : Formula d) (k : ℕ) (z : Sites F k → Bool) :=
  IsingGaugeDecision.energy F (z ∘ Sum.inl) + ∑ side : Bool,FerromagneticClique.walls (z ∘ group F k side)

theorem energy_eq (F : Formula d) (k : ℕ) (a : Fin (nv F k) → Bool) :
    IsingListPatch.sourceEnergy (network F k) a = logical F k (a ∘ labels F k) := by
  rw [network,IsingListPatch.numbered_energy,Fintype.sum_sum_type]
  unfold logical
  congr 1
  · let old := fun j => a (labels F k (.inl ((IsingSelectorRecords.vertex F).symm j)))
    have eq := IsingTwoTrackVerifier.source_energy F old
    simpa [old,Function.comp_def,IsingTwoTrackVerifier.source,IsingListPatch.sourceEnergy,endpoint,sign] using eq
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b _
    rw [Fintype.sum_prod_type]
    rfl

def extend (F : Formula d) (k : ℕ) (a : IsingGaugeGrid.State F) : Sites F k → Bool :=
  Sum.elim a (fun (side,_) => a (selectorVertex F side))

theorem uniform_group (F : Formula d) (k : ℕ) (a : IsingGaugeGrid.State F) (side : Bool) :
    extend F k a ∘ group F k side = fun _ => a (selectorVertex F side) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem logical_extend (F : Formula d) (k : ℕ) (a : IsingGaugeGrid.State F) :
    logical F k (extend F k a) = IsingGaugeDecision.energy F a := by
  simp only [logical,uniform_group,FerromagneticClique.constant,Finset.sum_const_zero,Nat.add_zero]
  rfl

abbrev State (F : Formula d) (k : ℕ) := IsingPatchLayout.State (IsingListPatch.order (nv F k) (ne F k))
def energy (F : Formula d) (k : ℕ) := IsingListPatch.physicalEnergy (network F k)
def base (F : Formula d) (k : ℕ) := IsingListPatch.baseline (nv F k) (ne F k)
def read (F : Formula d) (k : ℕ) (s : State F k) := IsingListPatch.rounded (network F k) s ∘ labels F k
def pack (F : Formula d) (k : ℕ) (a : IsingGaugeGrid.State F) : State F k :=
  IsingListPatch.lift (network F k) (extend F k a ∘ (labels F k).symm)
def start (F : Formula d) (k : ℕ) := pack F k (IsingImprovement.inactive F).val

theorem read_pack (F : Formula d) (k : ℕ) (a : IsingGaugeGrid.State F) :
    read F k (pack F k a) = extend F k a := by
  simp [read,pack,SignedCutQuotient.rounded_lift,Function.comp_def]

theorem rounded_bound (F : Formula d) (k : ℕ) (s : State F k) :
    base F k+2*logical F k (read F k s) ≤ energy F k s := by
  simpa only [energy_eq,base,read,energy] using IsingListPatch.rounded_le (network F k) s

theorem pack_energy (F : Formula d) (k : ℕ) (a : IsingGaugeGrid.State F) :
    energy F k (pack F k a) = base F k+2*IsingGaugeDecision.energy F a := by
  rw [energy,pack,IsingListPatch.lift_energy,energy_eq]
  simp [Function.comp_def,logical_extend,base]

theorem start_energy (F : Formula d) (k : ℕ) :
    energy F k (start F k) = base F k+2*(IsingGrid.offset F+1) := by
  rw [start,pack_energy,IsingGaugeDecision.energy,IsingGaugeDecision.selector_cost,
    (IsingImprovement.inactive F).property.2.1, (IsingImprovement.inactive F).property.2.2]
  rfl

/-- A strict improvement leaves zero slack for disagreements in either clique. -/
theorem improving (F : Formula d) (k : ℕ) (s : State F k) (better : energy F k s < energy F k (start F k)) :
    let z := read F k s
    IsingGaugeDecision.energy F (z ∘ Sum.inl) = IsingGrid.offset F ∧
    ∀ side, FerromagneticClique.walls (z ∘ group F k side) = 0 := by
  have bound := rounded_bound F k s
  rw [start_energy] at better
  rw [logical,Fintype.sum_bool] at bound
  have lower := IsingGaugeDecision.floor_le F (read F k s ∘ Sum.inl)
  refine ⟨by omega,?_⟩
  intro side
  cases side <;> omega

theorem improvement_iff (F : Formula d) (k : ℕ) :
    (∃ s : State F k, energy F k s < energy F k (start F k)) ↔ Nonempty (ParsimoniousCNF.Models F) := by
  constructor
  · rintro ⟨s,better⟩
    let z := read F k s ∘ Sum.inl
    have low := (improving F k s better).1
    let a := (IsingGaugeDecision.lowestEquiv F) ⟨z,low⟩
    exact ⟨(LocalReferenceSpin.activeEquiv F) (IsingImprovement.sector F a.1 true a.2)⟩
  · rintro ⟨m⟩
    refine ⟨pack F k (IsingImprovement.activeGround F m).val,?_⟩
    rw [pack_energy,start_energy,(IsingImprovement.activeGround F m).property]
    omega

/-- Every original raw input has the same acceptance decision after padding. -/
theorem verifier_iff (V : Machine) (x : Word) (w t k : ℕ) (total : Thermal.TotalAt V x w t) :
    let F := ParsimoniousCNF.verifierCNF V x w t
    (∃ s : State F k, energy F k s < energy F k (start F k)) ↔ Thermal.Accepts V x w t := by
  dsimp only
  rw [improvement_iff]
  exact (show Nonempty (ParsimoniousCNF.Models _) ↔ ∃ a, (ParsimoniousCNF.verifierCNF V x w t).eval a = true from
    ⟨fun ⟨a⟩ => ⟨a.val,a.property⟩, fun ⟨a,h⟩ => ⟨⟨a,h⟩⟩⟩).trans (ParsimoniousCNF.verifierCNF_sat_iff V x w t total)

end PhysicalPnp.VerifierCliquePadding
