import PhysicalPnp.IsingPatchDefects
import PhysicalPnp.GibbsPatterns

/-! The cube obtained by independently flipping interior centers in a flat
patch lift has a product partition function and an unchanged boundary decoding. -/

namespace PhysicalPnp.CenterDefectFamily

open IsingPatchDefects (Count block)
open IsingPatchLayout (Spin State)
open IsingSignedPatch (physicalEnergy)
open IsingPatchNetwork (Cable)
open LocalReferenceSpin (Formula)

abbrev Choice (N : ℕ) := Finset (Fin (Count N))

def center (N : ℕ) : Fin (Count N) ↪ Spin N where
  toFun i := block N i 0
  inj' := fun i j same => congrArg Prod.fst (IsingPatchDefects.disjoint N (a₁:=(i,0)) (a₂:=(j,0)) same)

/-- Only the selected center coordinates change. The original value at every other spin is retained. -/
def deform (x : State N) (A : Choice N) (v : Spin N) := if v∈A.map (center N) then !(x v) else x v

theorem block_center (A : Choice N) (i : Fin (Count N)) (j : Fin 5) :
    block N i j ∈ A.map (center N) ↔ i∈A ∧ j=0 := by
  constructor
  · intro h
    obtain ⟨u,hu,eq⟩ := Finset.mem_map.mp h
    have indices := IsingPatchDefects.disjoint N (a₁:=(u,0)) (a₂:=(i,j)) eq
    have ui : u=i := congrArg Prod.fst indices
    exact ⟨ui ▸ hu,(congrArg Prod.snd indices).symm⟩
  · rintro ⟨h,rfl⟩
    exact Finset.mem_map.mpr ⟨i,h,rfl⟩

theorem center_value (x : State N) (A : Choice N) (i : Fin (Count N)) :
    deform x A (block N i 0) = if i∈A then !(x (block N i 0)) else x (block N i 0) := by simp only [deform,block_center,and_true]

theorem arm_value (x : State N) (A : Choice N) (i : Fin (Count N)) (j : Fin 4) :
    deform x A (block N i j.succ) = x (block N i j.succ) := by simp only [deform,block_center,Fin.succ_ne_zero,and_false,if_false]

theorem boundary_value (x : State N) (A : Choice N) (p : Fin N) (r : IsingPatchLayout.Side N) :
    deform x A (IsingImprovementRadius.boundary p r) = x (IsingImprovementRadius.boundary p r) := by
  apply if_neg
  intro h
  obtain ⟨i,_,eq⟩ := Finset.mem_map.mp h
  exact IsingPatchDefects.block_ne_boundary N i 0 p r eq

@[simp] theorem deform_empty (x : State N) : deform x ∅=x := by funext v; simp [deform]

theorem distinct (x : State N) : Function.Injective (deform x) := by
  intro A B eq
  ext i
  have same := congrFun eq (block N i 0)
  by_cases a : i∈A <;> by_cases b : i∈B <;> cases v : x (block N i 0) <;> simp_all [center_value]

def Aligned (x : State N) := ∀ i j, x (block N i j)=x (block N i 0)

theorem lift_aligned (a : Fin N → Bool) : Aligned (IsingSignedPatch.lift a) := by
  intro i j
  simp only [IsingSignedPatch.lift,Function.comp_apply,IsingPatchDefects.block_label]

private theorem restore (x : State N) (A : Choice N) (i : Fin (Count N)) (fresh : i∉A) :
    IsingPatchDefects.repair (deform x (insert i A)) i (x (block N i 0)) = deform x A := by
  funext v
  by_cases same : v=block N i 0
  · subst v
    rw [IsingPatchDefects.repair,Function.update_self,center_value,if_neg fresh]
  · have ne : v≠center N i := same
    simp only [IsingPatchDefects.repair,Function.update_of_ne same,deform,Finset.map_insert,Finset.mem_insert,ne,false_or]

theorem energy (neg : Cable N → Bool) (x : State N) (flat : Aligned x) (A : Choice N) :
    physicalEnergy neg (deform x A) = physicalEnergy neg x + 4*A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A fresh ih =>
    have changed : deform x (insert i A) (block N i 0) = !(x (block N i 0)) := by simp [center_value]
    have arms (j : Fin 4) : deform x (insert i A) (block N i j.succ) = x (block N i 0) :=
      (arm_value _ _ _ _).trans (flat i _)
    rw [IsingPatchDefects.repair_energy neg _ i _ changed arms,restore x A i fresh,ih,Finset.card_insert_of_not_mem fresh]
    omega

theorem rounded_same (x : State N) (A : Choice N) :
    IsingSignedPatch.rounded (deform x A) = IsingSignedPatch.rounded x := by
  funext p
  let patch (s : State N) := fun r c => s (.inl (p,r,c))
  have eq (b : Bool) : IsingConsensus.error (patch (deform x A)) b = IsingConsensus.error (patch x) b :=
    Finset.sum_congr rfl (fun r _ => congrArg (fun a => HotChain.mismatch a b) (boundary_value x A p r))
  change IsingSignedPatch.majority (patch (deform x A))=IsingSignedPatch.majority (patch x)
  simp only [IsingSignedPatch.majority,eq]

theorem rounded_lift (a : Fin N→Bool) (A : Choice N) :
    IsingSignedPatch.rounded (deform (IsingSignedPatch.lift a) A)=a := by
  rw [rounded_same]
  funext i
  change IsingSignedPatch.majority (fun _ _ => a i)=a i
  cases a i <;> simp [IsingSignedPatch.majority,IsingConsensus.error,HotChain.mismatch]

theorem model_read (F : Formula d) (m : ParsimoniousCNF.Models F) (A : Choice (IsingTwoTrackVerifier.order F)) :
    IsingPinnedFeasibility.read F (deform (IsingImprovement.modelState F m) A)=m.val := by
  let x := IsingImprovement.modelState F m
  have eq : IsingImprovement.decodeGauge F (deform x A)=IsingImprovement.decodeGauge F x := by
    simp only [IsingImprovement.decodeGauge,IsingListPatch.rounded,rounded_same]
  rw [← IsingPinnedFeasibility.read_lift F m]
  change IsingPinnedFeasibility.read F (deform x A) = IsingPinnedFeasibility.read F x
  funext i
  simp only [IsingPinnedFeasibility.read,IsingPinnedFeasibility.relative,IsingPinnedFeasibility.vote,eq]

theorem model_energy (F : Formula d) (m : ParsimoniousCNF.Models F) (A : Choice (IsingTwoTrackVerifier.order F)) :
    IsingTwoTrackVerifier.energy F (deform (IsingImprovement.modelState F m) A)=IsingTwoTrackVerifier.floor F+4*A.card := by
  rw [← IsingImprovement.model_energy F m]
  apply energy
  exact lift_aligned _

theorem model_improves (F : Formula d) (m : ParsimoniousCNF.Models F) (A : Choice (IsingTwoTrackVerifier.order F)) :
    IsingPinnedFeasibility.Improves F (deform (IsingImprovement.modelState F m) A) ↔ A=∅ := by
  unfold IsingPinnedFeasibility.Improves
  rw [model_energy,IsingImprovement.reference_energy,← Finset.card_eq_zero]
  omega

def slice (x : State N) : Finset (State N) := Finset.univ.map ⟨deform x,distinct x⟩

@[simp] theorem deformed_mem (x : State N) (A : Choice N) : deform x A∈slice x :=
  Finset.mem_map.mpr ⟨A,Finset.mem_univ _,rfl⟩

@[simp] theorem origin_mem (x : State N) : x∈slice x := by simpa using deformed_mem x ∅

theorem slice_count (x : State N) : (slice x).card=2^(N^3) := by
  rw [slice,Finset.card_map,Finset.card_univ,Fintype.card_finset,IsingPatchDefects.block_count]

private theorem sum_slice {K : Type*} [AddCommMonoid K] (x : State N) (f : State N → K) :
    ∑ y ∈ slice x, f y = ∑ A : Choice N, f (deform x A) := by simp [slice]

private theorem powerset_sum {K : Type*} [CommSemiring K] (u : K) (N : ℕ) :
    (∑ A : Choice N, u^A.card)=(1+u)^(N^3) := by
  simpa only [Finset.prod_const,Finset.card_univ,IsingPatchDefects.block_count,Finset.powerset_univ] using
    (Finset.prod_one_add (f:=fun _ : Fin (Count N) => u) Finset.univ).symm

theorem partition {K : Type*} [CommSemiring K] (neg : Cable N → Bool) (x : State N) (flat : Aligned x) (z : K) :
    (∑ y ∈ slice x, z^(physicalEnergy neg y)) = z^(physicalEnergy neg x)*(1+z^4)^(N^3) := by
  rw [sum_slice]
  simp only [energy neg x flat,pow_add,pow_mul,← Finset.mul_sum,powerset_sum]

noncomputable section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Normalized Gibbs probability restricted to the explicit physical configurations in the slice. -/
def probabilityOn (E : State N → ℕ) (z : K) (x : State N) (event : State N → Prop) : K := by
  classical exact (∑ y ∈ slice x, if event y then z^(E y) else 0) / ∑ y ∈ slice x, z^(E y)

private theorem sum_at {α R : Type*} [AddCommMonoid R] (s : Finset α) (a : α) (f : α → R)
    (D : ∀ i, Decidable (i=a)) (present : a∈s) :
    (∑ i ∈ s, @ite R (i=a) (D i) (f i) 0)=f a := by
  rw [Finset.sum_eq_single_of_mem a present (fun i _ hi => if_neg hi),if_pos rfl]

theorem point_probability (neg : Cable N → Bool) (x : State N) (flat : Aligned x) {z : K} (positive : 0<z) (A : Choice N) :
    probabilityOn (physicalEnergy neg) z x (fun y => y=deform x A) =
      (z^4)^A.card/(1+z^4)^(N^3) := by
  classical
  rw [probabilityOn,sum_at _ _ (fun y : State N => z^(physicalEnergy neg y)) (fun y => Classical.propDecidable (y=deform x A)) (deformed_mem x A),partition neg x flat,energy neg x flat,pow_add,pow_mul]
  exact mul_div_mul_left _ _ (pow_pos positive _).ne'

theorem ambient_point (neg : Cable N → Bool) (x : State N) (flat : Aligned x) {z : K} (positive : 0<z) :
    GibbsPatterns.probability (physicalEnergy neg) z (fun y => y=x) ≤ 1/(1+z^4)^(N^3) := by
  classical
  let E := physicalEnergy neg
  have domain : 0 < ∑ y ∈ slice x, z^(E y) :=
    Finset.sum_pos (fun _ _ => pow_pos positive _) ⟨x,origin_mem x⟩
  have more : (∑ y ∈ slice x, z^(E y)) ≤ ∑ y, z^(E y) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => (pow_pos positive _).le)
  have restricted : GibbsPatterns.probability E z (fun y => y=x) ≤ probabilityOn E z x (fun y => y=x) := by
    simp only [GibbsPatterns.probability,GibbsPatterns.mass,probabilityOn,if_true]
    rw [sum_at _ _ (fun y => z^(E y)) (fun y => Classical.propDecidable (y=x)) (Finset.mem_univ x),
      sum_at _ _ (fun y => z^(E y)) (fun y => Classical.propDecidable (y=x)) (origin_mem x)]
    exact div_le_div_of_nonneg_left (pow_nonneg positive.le (E x)) domain more
  apply restricted.trans_eq
  simpa only [deform_empty,Finset.card_empty,pow_zero] using point_probability neg x flat positive (∅ : Choice N)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem on_congr (E : State N → ℕ) (z : K) (x : State N) {a b : State N → Prop}
    (agree : ∀ A, a (deform x A) ↔ b (deform x A)) : probabilityOn E z x a = probabilityOn E z x b := by
  classical
  unfold probabilityOn
  congr 1
  apply Finset.sum_congr rfl
  intro y hy
  obtain ⟨A,_,rfl⟩ := Finset.mem_map.mp hy
  simp only [show (⟨deform x,distinct x⟩ : Choice N ↪ State N) A = deform x A from rfl,agree A]

private theorem on_certain (E : State N → ℕ) {z : K} (positive : 0<z) (x : State N) {event : State N → Prop}
    (all : ∀ A, event (deform x A)) : probabilityOn E z x event=1 := by
  rw [on_congr E z x (b:=fun _ => True) (fun A => iff_true_intro (all A))]
  simp only [probabilityOn,if_true]
  exact div_self (Finset.sum_pos (fun _ _ => pow_pos positive _) ⟨x,origin_mem x⟩).ne'

/-- With this same restricted Gibbs law, an energy improvement requires no flipped centers,
while every configuration yields the original full model on the boundary. -/
theorem model_readouts (F : Formula d) (m : ParsimoniousCNF.Models F) {z : K} (positive : 0<z) :
    let x := IsingImprovement.modelState F m
    let N := IsingTwoTrackVerifier.order F
    probabilityOn (IsingTwoTrackVerifier.energy F) z x (IsingPinnedFeasibility.Improves F) = 1/(1+z^4)^(N^3) ∧
    probabilityOn (IsingTwoTrackVerifier.energy F) z x (fun y => IsingPinnedFeasibility.read F y=m.val) = 1 := by
  dsimp only
  let x := IsingImprovement.modelState F m
  let neg := IsingListPatch.cableSign (IsingTwoTrackVerifier.source F)
  refine ⟨?_,on_certain _ positive x (model_read F m)⟩
  have eq (A) : IsingPinnedFeasibility.Improves F (deform x A) ↔ deform x A = deform x ∅ :=
    (model_improves F m A).trans (distinct x).eq_iff.symm
  rw [on_congr (IsingTwoTrackVerifier.energy F) z x (b:=fun y => y=deform x ∅) eq]
  simpa only [Finset.card_empty,pow_zero] using point_probability neg x (lift_aligned _) positive ∅

theorem half_temperature (F : Formula d) (m : ParsimoniousCNF.Models F) :
    let x := IsingImprovement.modelState F m
    probabilityOn (IsingTwoTrackVerifier.energy F) (1/2:ℝ) x (IsingPinnedFeasibility.Improves F) =
      (16/17:ℝ)^((IsingTwoTrackVerifier.order F)^3) ∧
    probabilityOn (IsingTwoTrackVerifier.energy F) (1/2:ℝ) x (fun y => IsingPinnedFeasibility.read F y=m.val) = 1 := by
  obtain ⟨raw,read⟩ := model_readouts (K:=ℝ) F m (z:=1/2) (by norm_num)
  refine ⟨raw.trans ?_,read⟩
  rw [one_div,← inv_pow]
  congr 1
  norm_num

end

end PhysicalPnp.CenterDefectFamily
