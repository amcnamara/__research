import PhysicalPnp.IsingTwoTrackVerifier
import PhysicalPnp.SignedCut

/-! An explicit inactive state for every compiled formula. Rounding a
physical assignment of strictly smaller energy produces an actual model. -/

namespace PhysicalPnp.IsingImprovement

open LocalReferenceSpin (Formula)
open IsingTwoTrackVerifier (State source energy floor base)
open IsingSelectorRecords (vertex)

def sector (F : Formula d) (pin side : Bool) :
    IsingGaugeGrid.GroundAt F (IsingGaugeGrid.referenceSite F) pin side ≃ LocalReferenceSpin.GroundAt F side :=
  (IsingGaugeGrid.local_ground_equiv F pin side).trans
    ((IsingGrid.groundEquiv F side).trans (PlanarVerifierReadout.groundEquiv F side))

def inactive (F : Formula d) : IsingGaugeGrid.GroundAt F (IsingGaugeGrid.referenceSite F) false false :=
  (sector F false false).symm ((LocalReferenceSpin.inactiveEquiv F).symm ())

def active (F : Formula d) (a : ParsimoniousCNF.Models F) : IsingGaugeGrid.GroundAt F (IsingGaugeGrid.referenceSite F) false true :=
  (sector F false true).symm ((LocalReferenceSpin.activeEquiv F).symm a)

def pack (F : Formula d) (x : IsingGaugeGrid.State F) : State F := IsingListPatch.lift (source F) (x ∘ (vertex F).symm)

theorem pack_energy (F : Formula d) (x : IsingGaugeGrid.State F) : energy F (pack F x)=base F+2*IsingGaugeDecision.energy F x := by
  have back : (x ∘ (vertex F).symm) ∘ vertex F=x := by funext i; simp
  unfold energy pack
  rw [IsingListPatch.lift_energy,IsingTwoTrackVerifier.source_energy,back]
  rfl

/-- The inverse of the off-sector equivalence starts with zero logical bits.
The grid wires, gate values, false gauge and cable interiors are filled by
the corresponding encoders. -/
def reference (F : Formula d) : State F := pack F (inactive F).val

def activeGround (F : Formula d) (a : ParsimoniousCNF.Models F) : {x : IsingGaugeGrid.State F // IsingGaugeDecision.energy F x=IsingGrid.offset F} :=
  (IsingGaugeDecision.lowestEquiv F).symm ⟨false,active F a⟩

def modelState (F : Formula d) (a : ParsimoniousCNF.Models F) : State F := pack F (activeGround F a).val

theorem reference_energy (F : Formula d) : energy F (reference F)=floor F+2 := by
  rw [reference,pack_energy,IsingGaugeDecision.energy,IsingGaugeDecision.selector_cost,
    (inactive F).property.2.1,(inactive F).property.2.2]
  simp [floor,Nat.mul_add,Nat.add_assoc]

theorem model_energy (F : Formula d) (a : ParsimoniousCNF.Models F) : energy F (modelState F a)=floor F := by
  rw [modelState,pack_energy,(activeGround F a).property,floor]

def decodeGauge (F : Formula d) (x : State F) : IsingGaugeGrid.State F := IsingListPatch.rounded (source F) x ∘ vertex F

theorem round_bound (F : Formula d) (x : State F) : base F+2*IsingGaugeDecision.energy F (decodeGauge F x)≤energy F x := by
  have h := IsingListPatch.rounded_le (source F) x
  rw [IsingTwoTrackVerifier.source_energy] at h
  exact h

/-- Even a one-unit improvement on the two-unit physical gap rounds to
the exact lower energy of the integer-valued selector network. -/
theorem decoder_floor (F : Formula d) (x : State F) (better : energy F x<energy F (reference F)) :
    IsingGaugeDecision.energy F (decodeGauge F x)=IsingGrid.offset F := by
  rw [reference_energy,floor] at better
  have lo := IsingGaugeDecision.floor_le F (decodeGauge F x)
  have bound := round_bound F x
  omega

def modelOfImprovement (F : Formula d) (x : State F) (better : energy F x<energy F (reference F)) : ParsimoniousCNF.Models F :=
  let z := IsingGaugeDecision.lowestEquiv F ⟨decodeGauge F x,decoder_floor F x better⟩
  LocalReferenceSpin.activeEquiv F (sector F z.1 true z.2)

private theorem flat (k : ℕ) (b : Bool) : IsingSignedPatch.majority (fun _ _ => b : IsingConsensus.Patch k)=b := by
  cases b <;> simp [IsingSignedPatch.majority,IsingConsensus.error,HotChain.mismatch]

private theorem rounded_lift (F : IsingListPatch.Source n m) (s : Fin n→Bool) :
    IsingListPatch.rounded F (IsingListPatch.lift F s)=s := by
  funext v
  let r := IsingListPatch.original m v
  change IsingSignedPatch.majority (fun i j => IsingListPatch.lift F s (.inl (r,i,j)))=s v
  rw [funext (fun i => funext (fun j => IsingListPatch.lift_original F s v i j)),flat]

theorem decode_pack (F : Formula d) (x : IsingGaugeGrid.State F) : decodeGauge F (pack F x)=x := by
  rw [decodeGauge,pack,rounded_lift]
  funext v
  exact congrArg x ((vertex F).symm_apply_apply v)

theorem model_better (F : Formula d) (a : ParsimoniousCNF.Models F) : energy F (modelState F a)<energy F (reference F) := by
  rw [model_energy,reference_energy]
  omega

set_option maxHeartbeats 1600000 in
private theorem decode_ground (F : Formula d) (g : {x : IsingGaugeGrid.State F // IsingGaugeDecision.energy F x=IsingGrid.offset F})
    (better : energy F (pack F g.val)<energy F (reference F)) :
    (⟨decodeGauge F (pack F g.val),decoder_floor F (pack F g.val) better⟩ : {x : IsingGaugeGrid.State F // IsingGaugeDecision.energy F x=IsingGrid.offset F})=g :=
  @Subtype.ext (IsingGaugeGrid.State F) (fun x => IsingGaugeDecision.energy F x=IsingGrid.offset F)
    ⟨decodeGauge F (pack F g.val),decoder_floor F (pack F g.val) better⟩ g (decode_pack F g.val)

set_option maxHeartbeats 800000 in
theorem model_roundtrip (F : Formula d) (a : ParsimoniousCNF.Models F) :
    modelOfImprovement F (modelState F a) (model_better F a)=a := by
  simp only [modelOfImprovement,modelState]
  rw [decode_ground F (activeGround F a) (model_better F a)]
  unfold activeGround
  rw [(IsingGaugeDecision.lowestEquiv F).apply_symm_apply ⟨false,active F a⟩]
  change (LocalReferenceSpin.activeEquiv F) ((sector F false true) ((sector F false true).symm ((LocalReferenceSpin.activeEquiv F).symm a)))=a
  rw [(sector F false true).apply_symm_apply,(LocalReferenceSpin.activeEquiv F).apply_symm_apply]

def certificateOfImprovement (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t)
    (s : State (ParsimoniousCNF.verifierCNF V x w t))
    (better : energy _ s<energy _ (reference (ParsimoniousCNF.verifierCNF V x w t))) : Thermal.AcceptingCertificates V x w t :=
  ParsimoniousCNF.verifierModelsEquiv V x w t total (modelOfImprovement _ s better)

theorem improvement_iff_model (F : Formula d) : (∃ x,energy F x<energy F (reference F)) ↔ Nonempty (ParsimoniousCNF.Models F) := by
  constructor
  · rintro ⟨s,h⟩
    exact ⟨modelOfImprovement F s h⟩
  · rintro ⟨a⟩
    exact ⟨modelState F a,model_better F a⟩

def graph (F : Formula d) := SignedCut.ofPatch (IsingListPatch.cableSign (source F))
def weight (F : Formula d) (mask : State F) := SignedCut.weight (graph F) (reference F) mask
def cutOfModel (F : Formula d) (a : ParsimoniousCNF.Models F) := SignedCut.flip (reference F) (modelState F a)

theorem weight_eq (F : Formula d) (mask : State F) :
    weight F mask=(energy F (SignedCut.flip (reference F) mask):ℤ)-(energy F (reference F):ℤ) :=
  SignedCut.weight_eq (graph F) _ _

theorem cut_improves (F : Formula d) (mask : State F) : weight F mask<0 ↔ energy F (SignedCut.flip (reference F) mask)<energy F (reference F) := by
  rw [weight_eq]
  omega

theorem weight_lower (F : Formula d) (mask : State F) : -2≤weight F mask := by
  let x := SignedCut.flip (reference F) mask
  have rounded := round_bound F x
  have low := IsingGaugeDecision.floor_le F (decodeGauge F x)
  rw [weight_eq,reference_energy,floor]
  change -2≤(energy F x:ℤ)-_
  omega

theorem negative_values (F : Formula d) (mask : State F) (neg : weight F mask<0) : weight F mask= -2 ∨ weight F mask= -1 := by
  have low := weight_lower F mask
  omega

theorem cutOfModel_weight (F : Formula d) (a : ParsimoniousCNF.Models F) : weight F (cutOfModel F a) = -2 := by
  rw [weight_eq,cutOfModel,SignedCut.flip_between,model_energy,reference_energy]
  omega

def modelOfCut (F : Formula d) (mask : State F) (better : weight F mask<0) :=
  modelOfImprovement F (SignedCut.flip (reference F) mask) ((cut_improves F mask).mp better)

theorem cut_roundtrip (F : Formula d) (a : ParsimoniousCNF.Models F) :
    modelOfCut F (cutOfModel F a) (by rw [cutOfModel_weight]; decide)=a := by
  simp only [modelOfCut,cutOfModel,SignedCut.flip_between]
  exact model_roundtrip F a

theorem cuts_iff (F : Formula d) : (∃ mask,weight F mask<0) ↔ Nonempty (ParsimoniousCNF.Models F) :=
  (SignedCut.improves_iff (graph F) (reference F)).trans (improvement_iff_model F)

theorem negative_iff_minus_two (F : Formula d) : (∃ mask,weight F mask<0) ↔ ∃ mask,weight F mask= -2 := by
  constructor
  · intro neg
    obtain ⟨a⟩ := (cuts_iff F).mp neg
    exact ⟨cutOfModel F a,cutOfModel_weight F a⟩
  · rintro ⟨mask,h⟩
    exact ⟨mask,by rw [h]; decide⟩

def certificateOfCut (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t)
    (mask : State (ParsimoniousCNF.verifierCNF V x w t)) (better : weight _ mask<0) : Thermal.AcceptingCertificates V x w t :=
  ParsimoniousCNF.verifierModelsEquiv V x w t total (modelOfCut _ mask better)

/-- A supplied mask may be tested and decoded without a proof argument
or a search for a satisfying assignment. -/
def tryCertificate (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t)
    (mask : State (ParsimoniousCNF.verifierCNF V x w t)) : Option (Thermal.AcceptingCertificates V x w t) :=
  if better : weight (ParsimoniousCNF.verifierCNF V x w t) mask<0 then some (certificateOfCut V x w t total mask better) else none

theorem tryCertificate_iff (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t)
    (mask : State (ParsimoniousCNF.verifierCNF V x w t)) :
    (tryCertificate V x w t total mask).isSome=true ↔ weight (ParsimoniousCNF.verifierCNF V x w t) mask<0 := by
  unfold tryCertificate
  split <;> simp_all

def cutOfCertificate (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) (c : Thermal.AcceptingCertificates V x w t) :=
  cutOfModel _ ((ParsimoniousCNF.verifierModelsEquiv V x w t total).symm c)

theorem certificate_weight (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) (c : Thermal.AcceptingCertificates V x w t) :
    weight _ (cutOfCertificate V x w t total c)= -2 := cutOfModel_weight _ _

theorem certificate_roundtrip (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) (c : Thermal.AcceptingCertificates V x w t) :
    certificateOfCut V x w t total (cutOfCertificate V x w t total c) (by rw [certificate_weight]; decide)=c := by
  simp only [certificateOfCut,cutOfCertificate,cut_roundtrip,Equiv.apply_symm_apply]

theorem cut_iff_certificate (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) :
    (∃ mask, weight (ParsimoniousCNF.verifierCNF V x w t) mask<0) ↔ Nonempty (Thermal.AcceptingCertificates V x w t) :=
  (cuts_iff _).trans (ParsimoniousCNF.verifierModelsEquiv V x w t total).nonempty_congr

theorem cut_iff_accepts (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) :
    (∃ mask, weight (ParsimoniousCNF.verifierCNF V x w t) mask<0) ↔ Thermal.Accepts V x w t := by
  rw [cut_iff_certificate V x w t total]
  constructor
  · rintro ⟨⟨c,halts⟩⟩
    exact ⟨Thermal.word c,Thermal.word_bound c,halts⟩
  · rintro ⟨c,lim,halts⟩
    exact ⟨Thermal.encodeWord c lim,by simpa only [Thermal.word_encode] using halts⟩

def language (V : Machine) (w t : Polynomial ℕ) : Language := fun x =>
  let F := ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)
  decide (∃ mask,weight F mask<0)

def noImprovementLanguage (V : Machine) (w t : Polynomial ℕ) : Language := fun x =>
  let F := ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)
  decide (∀ mask,0≤weight F mask)

abbrev optimalLanguage := noImprovementLanguage

theorem optimal_iff (F : Formula d) : (∀ mask,0≤weight F mask) ↔ ∀ s,energy F (reference F)≤energy F s :=
  SignedCut.optimal_iff (graph F) (reference F)

theorem language_correct (V : Machine) (w t : Polynomial ℕ) (x : Word) (total : Thermal.TotalAt V x (w.eval x.length) (t.eval x.length)) :
    language V w t x=true ↔ Thermal.Accepts V x (w.eval x.length) (t.eval x.length) := by
  rw [language,decide_eq_true_eq,cut_iff_accepts V x _ _ total]

private theorem complement_test (f : X→ℤ) [Decidable (∀ u,0≤f u)] [Decidable (∃ u,f u<0)] :
    decide (∀ u,0≤f u)= !decide (∃ u,f u<0) := by
  by_cases hit : ∃ u,f u<0
  · have no : ¬∀ u,0≤f u := fun all => hit.elim (fun u h => (not_lt_of_ge (all u)) h)
    simp [hit,no]
  · have all (u : X) : 0≤f u := le_of_not_gt (fun bad => hit ⟨u,bad⟩)
    simp [all,hit]

theorem no_improvement_complement (V : Machine) (w t : Polynomial ℕ) : noImprovementLanguage V w t=fun x => !(language V w t x) := by
  funext x
  exact complement_test (weight (ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)))

theorem cut_iff_floor (F : Formula d) : (∃ mask,weight F mask<0) ↔ ∃ s,energy F s=floor F := by
  constructor
  · intro cut
    obtain ⟨a⟩ := (cuts_iff F).mp cut
    exact ⟨modelState F a,model_energy F a⟩
  · rintro ⟨s,good⟩
    apply (SignedCut.improves_iff (graph F) (reference F)).mpr
    refine ⟨s,?_⟩
    change energy F s<energy F (reference F)
    rw [good,reference_energy]
    omega

theorem same_floor_language (V : Machine) (w t : Polynomial ℕ) : language V w t=IsingTwoTrackVerifier.language V w t := by
  funext x
  unfold language IsingTwoTrackVerifier.language
  apply decide_eq_decide.mpr
  exact cut_iff_floor _

theorem p_equals_np_iff_improvement : PEqualsNP ↔ ∀ (V : Machine) (w t : Polynomial ℕ),
    (∀ x,Thermal.TotalAt V x (w.eval x.length) (t.eval x.length)) → InP (language V w t) := by
  simp only [same_floor_language,IsingTwoTrackVerifier.p_equals_np_iff_two_track_floor]

end PhysicalPnp.IsingImprovement
