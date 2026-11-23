import PhysicalPnp.IsingSelectorRecords
import PhysicalPnp.IsingListPatch

/-! A two-track square lattice of local unit bonds with a two-unit gap
for every bounded verifier, and polynomial bounds on the physical hardware. -/

namespace PhysicalPnp.IsingTwoTrackVerifier

open LocalReferenceSpin (Formula)
open IsingSelectorRecords (n m vertex)
open IsingPatchLayout (Rectangle)

def source (F : Formula d) : IsingListPatch.Source (n F) (m F) where
  left i := IsingSelectorRecords.endpoint F i false
  right i := IsingSelectorRecords.endpoint F i true
  negative := IsingSelectorRecords.negative F

abbrev order (F : Formula d) := IsingListPatch.order (n F) (m F)
abbrev State (F : Formula d) := IsingPatchLayout.State (order F)
def energy (F : Formula d) := IsingListPatch.physicalEnergy (source F)
def base (F : Formula d) := IsingListPatch.baseline (n F) (m F)
def floor (F : Formula d) := base F+2*IsingGrid.offset F

theorem source_energy (F : Formula d) (a : Fin (n F)→Bool) :
    IsingListPatch.sourceEnergy (source F) a=IsingGaugeDecision.energy F (a ∘ vertex F) :=
  IsingSelectorRecords.records_energy F a

def IsMinimum (F : Formula d) (e : ℕ) := (∀ x,e≤energy F x) ∧ ∃ x,energy F x=e

theorem transfer (F : Formula d) {h : ℕ} (ground : IsingGaugeDecision.IsMinimum F h) :
    IsMinimum F (base F+2*h) := by
  have lower (s : Fin (n F)→Bool) : h≤IsingListPatch.sourceEnergy (source F) s := by
    rw [source_energy]
    exact ground.1 _
  obtain ⟨x,attained⟩ := ground.2
  let s := x ∘ (vertex F).symm
  have back : s ∘ vertex F=x := by funext i; simp [s]
  refine ⟨fun a => IsingListPatch.ground_lower (source F) lower a,IsingListPatch.lift (source F) s,?_⟩
  change IsingListPatch.physicalEnergy _ _=_
  rw [IsingListPatch.lift_energy,source_energy,back,attained]; rfl

theorem verifier_minimum (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) :
    let F := ParsimoniousCNF.verifierCNF V x w t
    IsMinimum F (if 0<Fintype.card (Thermal.AcceptingCertificates V x w t) then floor F else floor F+2) := by
  dsimp only
  have h := transfer _ (IsingGaugeDecision.verifier_minimum V x w t total)
  split_ifs at h ⊢ with e <;> simpa [floor,Nat.mul_add,Nat.add_assoc] using h

def language (V : Machine) (w t : Polynomial ℕ) : Language := fun x =>
  let F := ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)
  decide (∃ a : State F,energy F a=floor F)

theorem p_equals_np_iff_two_track_floor : PEqualsNP ↔ ∀ (V : Machine) (w t : Polynomial ℕ),
    (∀ x,Thermal.TotalAt V x (w.eval x.length) (t.eval x.length)) → InP (language V w t) := by
  have same (V : Machine) (w t : Polynomial ℕ) (total : ∀ x,Thermal.TotalAt V x (w.eval x.length) (t.eval x.length)) :
      language V w t=IsingGaugeReadout.language V w t := by
    funext x
    let F := ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)
    let count := Fintype.card (Thermal.AcceptingCertificates V x (w.eval x.length) (t.eval x.length))
    have g := verifier_minimum V x _ _ (total x)
    change IsMinimum F (if 0<count then floor F else floor F+2) at g
    simp only [language,IsingGaugeReadout.language,IsingGaugeReadout.verifier_count V x _ _ (total x)]
    change decide (∃ a : State F,energy F a=floor F)=decide (0<count)
    by_cases yes : 0<count
    · rw [if_pos yes] at g
      simp [yes,g.2]
    · rw [if_neg yes] at g
      have no : ¬ ∃ a : State F,energy F a=floor F := by
        rintro ⟨a,ha⟩
        have bound := g.1 a
        omega
      simp [yes,no]
  rw [IsingGaugeReadout.p_equals_np_iff_relative_pair]
  exact ⟨fun h V w t total => (same V w t total).symm ▸ h V w t total,
    fun h V w t total => same V w t total ▸ h V w t total⟩

private theorem segment_bounds {N : ℕ} (b : IsingPatchLayout.Bond N) :
    (IsingPatchLayout.segment b).2.1<N*(IsingPatchNetwork.width N+1) ∧
    (IsingPatchLayout.segment b).2.2<IsingPatchNetwork.width N+1+(N*N)*4 := by
  rcases IsingPatchLayout.fits b with ⟨h,_⟩|⟨h,_⟩
  · rw [h]; exact IsingPatchLayout.bounds _
  · rw [h]; exact IsingPatchLayout.bounds _

private def slot {N : ℕ} (b : IsingPatchLayout.Bond N) : Bool × Rectangle N :=
  let p := IsingPatchLayout.segment b
  (p.1,⟨p.2.1,(segment_bounds b).1⟩,⟨p.2.2,(segment_bounds b).2⟩)

theorem bond_bound (N : ℕ) : Fintype.card (IsingPatchLayout.Bond N)≤2*Fintype.card (Rectangle N) := by
  have inj : Function.Injective (@slot N) := fun a b h => IsingPatchLayout.segment_injective N
    (congrArg (fun q : Bool × Rectangle N => (q.1,q.2.1.val,q.2.2.val)) h)
  simpa only [Fintype.card_prod,Fintype.card_bool] using Fintype.card_le_of_injective _ inj

theorem verifier_area (V : Machine) (w t : Polynomial ℕ) (x : Word) :
    let F := ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)
    let r := (PlanarVerifierReadout.resourcePolynomial V w t).eval x.length
    Fintype.card (Rectangle (order F))≤45*(27*r+2)^4 := by
  dsimp only
  let F := ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)
  let r := (PlanarVerifierReadout.resourcePolynomial V w t).eval x.length
  have h := IsingSelectorRecords.verifier_size V w t x
  change n F≤5*r ∧ m F≤11*r+1 at h
  have pos : 0<order F := by change 0<n F+2*(IsingSelectorRecords.oldCount F+1); omega
  have size : order F≤27*r+2 := by change n F+2*m F≤_; omega
  exact (IsingSpatialWitness.area_bound _ pos).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size _))

end PhysicalPnp.IsingTwoTrackVerifier
