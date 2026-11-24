import PhysicalPnp.VerifierProjectionLineSuperposition
import PhysicalPnp.ProjectionPaddingReadout
import PhysicalPnp.VerifierMaskBoundedRepair

/-! Supply a coherent input with uniform amplitudes on the public sign slots.
All remaining private bits are zero and the clean reversible apparatus runs
its original circuit. State preparation is specified as an input vector. -/
namespace PhysicalPnp.VerifierMaskSlotSuperposition

open VerifierProjectionLine.Superposition (Mask H amplitude state unitary projector)
open VerifierMaskSlots (slots masks)
open private label label_injective from PhysicalPnp.VerifierProjectionLineSuperposition
open private bits of_bits from PhysicalPnp.VerifierMaskEntropy
open scoped BigOperators

attribute [local irreducible] BinarySATMembership.verifier VerifierProjectionLine.Superposition.unitary VerifierProjectionLine.Superposition.projector VerifierProjectionLine.Clean.prepared
noncomputable section

def h (x : Word) := (slots .top x).count true

def pool (x : Word) : Finset (Mask x.length) :=
  Finset.univ.filter (fun m=>List.ofFn m∈masks (slots .top x))

theorem allowed (x : Word) (m : Mask x.length) : m∈pool x ↔
    ∀ i : Fin x.length,m i=true → (slots .top x)[i.val]?=some true := by
  simp only [pool,Finset.mem_filter,Finset.mem_univ,true_and,ProjectionPadding.masks_iff,
    List.length_ofFn,VerifierMaskSlots.slot_length]
  constructor
  · intro all_ i yes
    exact all_ i.val (by simpa [List.getElem?_ofFn,i.isLt] using yes)
  · intro all_ j yes
    by_cases bound : j<x.length
    · exact all_ ⟨j,bound⟩ (by simpa [List.getElem?_ofFn,bound] using yes)
    · simp [List.getElem?_ofFn,bound] at yes

theorem pool_card (x : Word) : (pool x).card=2^h x := by
  have image : (pool x).image List.ofFn=(masks (slots .top x)).toFinset := by
    ext w
    simp only [Finset.mem_image,List.mem_toFinset]
    constructor
    · rintro ⟨m,mem,rfl⟩
      exact (Finset.mem_filter.mp mem).2
    · intro mem
      have len:=((ProjectionPadding.masks_iff _ _).mp mem).1.trans (VerifierMaskSlots.slot_length _ _)
      exact ⟨bits x w len,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [of_bits] using mem⟩,of_bits x w len⟩
  rw [←Finset.card_image_of_injective _ (List.ofFn_injective (α:=Bool)),image,
    List.toFinset_card_of_nodup (VerifierMaskSlots.masks_nodup _),VerifierMaskSlots.length_masks]
  rfl

def coeff (x : Word) (m : Mask x.length) : ℂ := if m∈pool x then amplitude (h x) else 0

def input (x : Word) : H x.length := state x (coeff x)

private theorem coeff_mass (x : Word) (m : Mask x.length) :
    ‖coeff x m‖^2=if m∈pool x then 1/(2:ℝ)^h x else 0 := by
  by_cases p : m∈pool x <;> simp [coeff,p,VerifierProjectionLine.Superposition.amplitude_mass]

theorem input_norm (x : Word) : ‖input x‖=1 := by
  have square : ‖input x‖^2=1 := by
    rw [input,VerifierProjectionLine.Superposition.state_mass]
    simp_rw [coeff_mass]
    simp [Finset.sum_ite,Finset.sum_const,nsmul_eq_mul,pool_card]
  nlinarith [norm_nonneg (input x)]

private theorem mode_at {A : Type*} [Fintype A] [DecidableEq A] (e c : A) (v : ℂ) :
    (v • QuantumSearchRegister.mode e) c=if e=c then v else 0 := by
  by_cases eq : e=c
  · subst c; simp [QuantumSearchRegister.mode,EuclideanSpace.single_apply]
  · simp [QuantumSearchRegister.mode,EuclideanSpace.single_apply,eq,Ne.symm eq]

private theorem at_label (x : Word) (m : Mask x.length) :
    input x (label x m false)=coeff x m := by
  classical
  rw [input,state,QuantumSearchRegister.at_sum]
  simp_rw [mode_at]
  have eq (j : Mask x.length) : label x j false=label x m false ↔ j=m :=
    (label_injective x (fun _=>false)).eq_iff
  simp only [eq,Finset.sum_ite_eq',Finset.mem_univ,if_true]

/-- The full computational-basis support consists precisely of the clean
preparations for the given file, with zeroes at every non-sign flag. -/
theorem input_support (x : Word) (c : VerifierProjectionLine.Clean.State x.length) :
    input x c≠0 ↔ ∃m∈pool x,c=VerifierProjectionLine.Clean.prepared x (List.ofFn m) false := by
  classical
  constructor
  · contrapose!
    intro outside
    rw [input,state,QuantumSearchRegister.at_sum]
    simp_rw [mode_at]
    apply Finset.sum_eq_zero
    intro m _
    by_cases keep : m∈pool x
    · have ne : label x m false≠c := Ne.symm (outside m keep)
      rw [if_neg ne]
    · simp [coeff,keep]
  · rintro ⟨m,keep,rfl⟩
    change input x (label x m false)≠0
    rw [at_label]
    intro zero
    have mass:=coeff_mass x m
    simp [zero,keep] at mass
    exact (ne_of_gt (by positivity : 0<(2:ℝ)^h x)) mass.symm

def born (x : Word) : ℝ :=
  ‖projector x.length ((unitary x.length : Module.End ℂ _) (input x))‖^2

theorem born_count (x : Word) :
    born x=(Nat.card (VerifierProjectionLine.Fiber x true):ℝ)/(2:ℝ)^h x := by
  classical
  rw [born,input,VerifierProjectionLine.Superposition.born_amplitudes]
  have factor (m : Mask x.length) :
      (if BinarySATVerifier.accepts x (List.ofFn m) then ‖coeff x m‖^2 else 0)=
        if BinarySATVerifier.accepts x (List.ofFn m) then 1/(2:ℝ)^h x else 0 := by
    cases yes : BinarySATVerifier.accepts x (List.ofFn m) with
    | false=>rfl
    | true=>
      have keep : m∈pool x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(List.mem_filter.mp
        ((VerifierMaskSlots.mem_iff _ _).mpr yes)).1⟩
      simp [coeff_mass,keep]
  simp only [factor,Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
  rw [←Nat.card_congr (VerifierProjectionLine.fiberEquiv x true),Nat.card_eq_fintype_card,Fintype.card_subtype]
  ring

theorem positive_iff (x : Word) : 0<born x ↔ HistoryCNF.binarySATLanguage x=true := by
  rw [born_count,VerifierMaskEntropy.card_fiber,div_pos_iff_of_pos_right (by positivity),Nat.cast_pos,
    List.length_pos_iff_exists_mem,BinarySATGrammar.sat_iff]
  simp only [VerifierMaskSlots.mem_iff,BinarySATMembership.accepts_iff]

/-- Both alternatives use the same public file. The first returns a checked
classical mask. The second quantifies the exact clean flag's Born probability
on the supplied sign-slot state. -/
theorem repair_or_born (t : ℕ) (x : Word) (yes : HistoryCNF.binarySATLanguage x=true) :
    (∃w,VerifierMaskBoundedRepair.recover t x=some w ∧ BinarySATVerifier.accepts x w=true) ∨
      (3:ℝ)^(t+1)/2^h x≤born x := by
  by_cases small : Nat.card (VerifierProjectionLine.Fiber x true)<3^(t+1)
  · obtain ⟨w,hit⟩:=Option.isSome_iff_exists.mp ((VerifierMaskBoundedRepair.small_fiber t x small).mpr yes)
    exact Or.inl ⟨w,hit,VerifierMaskBoundedRepair.recover_sound t x w hit⟩
  · right
    rw [born_count]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.le_of_not_gt small

/-- Two repeated positive occurrences give three accepting masks among the
four sign-slot assignments. The calculation uses the original raw bytes. -/
theorem two_occurrences : born (VerifierMaskMultiplicity.file 2)=3/4 := by
  rw [born_count,VerifierMaskEntropy.card_fiber]
  have cnt : (VerifierMaskSlots.candidates (VerifierMaskMultiplicity.file 2)).length=3 := by decide +kernel
  have dim : h (VerifierMaskMultiplicity.file 2)=2 := by decide +kernel
  rw [cnt,dim]; norm_num

end
end PhysicalPnp.VerifierMaskSlotSuperposition
