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

end PhysicalPnp.CenterDefectFamily
