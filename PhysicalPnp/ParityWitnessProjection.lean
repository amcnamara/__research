import PhysicalPnp.ParityCutRank

/-! An arbitrary number of hidden spins can be used to represent a set of
visible witnesses by admissible parity errors. The visible image of each
error fiber is a coset of the same translation space. -/

namespace PhysicalPnp.ParityWitnessProjection

open ParityCutRank (Space)

def Rigid (S : Finset (Space n)) : Prop :=
  ∀ d,(∀ v∈S,v+d∈S) → d=0

/-- Both the reported parities and the visible readout may have offsets.
The error selector may be any finite set, including a weighted budget. -/
def Represents (A : Space h→ₗ[ZMod 2] Space t) (P : Space h→ₗ[ZMod 2] Space n)
    (want : Space t) (shift : Space n) (allowed : Finset (Space t)) (S : Finset (Space n)) : Prop :=
  ∀ v,v∈S ↔ ∃ x,P x+shift=v ∧ A x-want∈allowed

theorem translate (A : Space h→ₗ[ZMod 2] Space t) (P : Space h→ₗ[ZMod 2] Space n)
    {want shift allowed S} (rep : Represents A P want shift allowed S) {d : Space h}
    (invisible : A d=0) (v : Space n) (mem : v∈S) : v+P d∈S := by
  obtain ⟨x,px,ok⟩ := (rep v).1 mem
  refine (rep _).2 ⟨x+d,?_,?_⟩
  · rw [map_add,←px]; abel
  · simpa [invisible] using ok

private theorem twice (d : Space n) : d+d=0 := by
  have eq (v : ZMod 2) : v+v=0 := by revert v; decide
  funext i; exact eq (d i)

/-- A nonzero binary translation partitions a stable finite set into pairs,
distinguished by a coordinate on which the translation is nonzero. -/
theorem odd_rigid (S : Finset (Space n)) (odd : S.card%2=1) : Rigid S := by
  intro d stable
  by_contra ne
  obtain ⟨i,bit⟩ := Function.ne_iff.mp ne
  change d i≠0 at bit
  let lo := S.filter (fun v=>v i=0)
  let hi := S.filter (fun v=>v i≠0)
  have toggle (a b : ZMod 2) : b≠0 → (a+b=0 ↔ a≠0) := by revert a b; decide
  have eq : lo.image (fun v=>v+d)=hi := by
    ext v
    constructor
    · intro h
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨vs,z⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨stable u vs,by change u i+d i≠0; simpa [z] using bit⟩
    · intro h
      obtain ⟨vs,nz⟩ := Finset.mem_filter.mp h
      refine Finset.mem_image.mpr ⟨v+d,Finset.mem_filter.mpr ⟨stable v vs,(toggle _ _ bit).2 nz⟩,?_⟩
      rw [add_assoc,twice,add_zero]
  have balanced : lo.card=hi.card := by
    rw [←eq,Finset.card_image_of_injective _ (fun _ _ h=>add_right_cancel h)]
  have split : lo.card+hi.card=S.card := Finset.filter_card_add_filter_neg_card_eq_card ..
  omega

theorem labels_lower (A : Space h→ₗ[ZMod 2] Space t) (P : Space h→ₗ[ZMod 2] Space n)
    {want shift allowed S} (rep : Represents A P want shift allowed S) (rigid : Rigid S) :
    S.card≤allowed.card := by
  classical
  let lift (v : ↥S) : Space h := ((rep v.val).1 v.property).choose
  have visible (v : ↥S) : P (lift v)+shift=v.val := ((rep v.val).1 v.property).choose_spec.1
  let err (v : ↥S) : ↥allowed := ⟨A (lift v)-want,((rep v.val).1 v.property).choose_spec.2⟩
  have inj : Function.Injective err := by
    intro u v same
    have eq : A (lift u)-want=A (lift v)-want := congrArg Subtype.val same
    have null : A (lift u-lift v)=0 := by rw [map_sub,sub_eq_zero.mpr (sub_left_inj.mp eq)]
    have period := rigid (P (lift u-lift v)) (translate A P rep null)
    rw [map_sub,sub_eq_zero] at period
    apply Subtype.ext
    rw [←visible u,←visible v,period]
  simpa using Fintype.card_le_of_injective err inj

theorem odd_lower (A : Space h→ₗ[ZMod 2] Space t) (P : Space h→ₗ[ZMod 2] Space n)
    {want shift allowed S} (rep : Represents A P want shift allowed S) (odd : S.card%2=1) :
    S.card≤allowed.card := labels_lower A P rep (odd_rigid S odd)

end PhysicalPnp.ParityWitnessProjection
