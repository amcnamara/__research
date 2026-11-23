import PhysicalPnp.SignedCutQuotient
import PhysicalPnp.IsingReferenceMatching

/-! The signed pair-list quotient specializes to the standby state of every
compiled verifier. Stars exhibit a quadratic difference between physical and
source cover sizes, even when improving the supplied orientation is possible. -/

namespace PhysicalPnp.SignedCutQuotientExamples

open SignedCutQuotient (graph sourceWeight physicalWeight project)
open IsingListPatch (Source sourceEnergy lift)
open IsingPatchNetwork (Cable)
open IsingPatchLayout (Spin)
open IsingReferenceMatching (finalBond port)
open SignedCutCoverBudget (CoversBroken)
open LocalReferenceSpin (Formula)
open IsingTwoTrackVerifier (source)

def standbySource (F : Formula d) := (IsingImprovement.inactive F).val ∘ (IsingSelectorRecords.vertex F).symm

theorem standby_lift (F : Formula d) (u : Fin (IsingSelectorRecords.n F)→Bool) :
    IsingImprovement.weight F (lift (source F) u)=2*sourceWeight (source F) (standbySource F) u :=
  SignedCutQuotient.lift_weight _ _ _

theorem standby_project (F : Formula d) (S : IsingTwoTrackVerifier.State F) :
    2*sourceWeight (source F) (standbySource F) (IsingListPatch.rounded (source F) S)≤IsingImprovement.weight F S := by
  rw [← SignedCutQuotient.project_eq_rounded (source F) (standbySource F) S]
  exact SignedCutQuotient.project_weight _ _ _

theorem standby_negative (F : Formula d) :
    (∃ S,IsingImprovement.weight F S<0) ↔ ∃ u,sourceWeight (source F) (standbySource F) u<0 :=
  SignedCutQuotient.negative_iff _ _

theorem standby_negative_value (F : Formula d) (u : Fin (IsingSelectorRecords.n F)→Bool)
    (negative : sourceWeight (source F) (standbySource F) u<0) :
    sourceWeight (source F) (standbySource F) u= -1 := by
  have bound := IsingImprovement.weight_lower F (lift (source F) u)
  rw [standby_lift] at bound
  omega

theorem source_accepts (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) :
    let F := ParsimoniousCNF.verifierCNF V x w t
    (∃ u,sourceWeight (source F) (standbySource F) u= -1) ↔ Thermal.Accepts V x w t := by
  dsimp only
  let F := ParsimoniousCNF.verifierCNF V x w t
  rw [← IsingImprovement.cut_iff_accepts V x w t total,standby_negative]
  exact ⟨fun ⟨u,h⟩ => ⟨u,by rw [h]; decide⟩,fun ⟨u,h⟩ => ⟨u,standby_negative_value F u h⟩⟩

/-- On every actual compiled formula one can give a source cover with n
vertices. Its standby lift needs at least N(N−3), where N=n+2m. -/
theorem standby_cover_gap (F : Formula d) :
    (∃ C,CoversBroken (SignedCut.ofListSource (source F)) (standbySource F) C ∧ C.card=IsingSelectorRecords.n F) ∧
    ∀ C,CoversBroken (IsingImprovement.graph F) (IsingImprovement.reference F) C →
      IsingTwoTrackVerifier.order F*(IsingTwoTrackVerifier.order F-3)≤C.card := by
  refine ⟨⟨Finset.univ,fun _ _ => Or.inl (Finset.mem_univ _),by simp⟩,?_⟩
  intro C cover
  apply (IsingReferenceMatching.quadratic_lower F).trans
  exact IsingReferenceMatching.cover_lower F C (fun b h => cover b (Finset.mem_filter.mp h).2)

def MinimumCover [DecidableEq V] (G : SignedCut.Network V E) (x : V→Bool) (k : ℕ) :=
  (∀ C,CoversBroken G x C → k≤C.card) ∧ ∃ C,CoversBroken G x C ∧ C.card=k

private def cableCost (neg : Cable N→Bool) (s : Fin N→Bool) (e : Cable N) :=
  IsingSignedPatch.edgeCost (neg e) (s e.1.val.1) (s e.1.val.2)

private theorem final_cost (neg : Cable N→Bool) (s : Fin N→Bool) (e : Cable N) :
    SignedCut.cost (SignedCut.ofPatch neg) (IsingSignedPatch.lift s) (finalBond e)=cableCost neg s e := by
  let f q i j := IsingSignedPatch.edgeCost q (s i) (s j)
  have diag (i) : f false i i=0 := by simp [f,IsingSignedPatch.edgeCost,HotChain.mismatch]
  exact (IsingSignedPatch.last_bond neg f diag e (Fin.last (IsingPatchLayout.len e))).trans (if_pos rfl)

/-- A canonical lift puts one broken bond on the private final segment of
each frustrated cable. Every cover needs one endpoint per frustrated cable. -/
theorem lift_cover (neg : Cable N→Bool) (s : Fin N→Bool) :
    MinimumCover (SignedCut.ofPatch neg) (IsingSignedPatch.lift s) (IsingSignedPatch.logicalEnergy neg s) := by
  let G := SignedCut.ofPatch neg
  let x := IsingSignedPatch.lift s
  let bad := Finset.univ.filter fun e => cableCost neg s e≠0
  have unit (b : IsingPatchLayout.Bond N) : SignedCut.cost G x b≤1 := IsingSignedPatch.unit_cost neg x b
  have count : bad.card=IsingSignedPatch.logicalEnergy neg s := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro e _
    have h := unit (finalBond e)
    change SignedCut.cost (SignedCut.ofPatch neg) (IsingSignedPatch.lift s) (finalBond e)≤1 at h
    rw [final_cost] at h
    change (if cableCost neg s e≠0 then 1 else 0)=cableCost neg s e
    split <;> omega
  have lower (C : Finset (Spin N)) (cover : CoversBroken G x C) : bad.card≤C.card := by
    let side (e : bad) := decide (port (finalBond e.val) false∉C)
    have present (e : bad) : port (finalBond e.val) (side e)∈C := by
      have nonzero := (Finset.mem_filter.mp e.property).2
      have choice := cover (finalBond e.val) (fun h => nonzero ((final_cost neg s e.val).symm.trans h))
      change port (finalBond e.val) false∈C ∨ port (finalBond e.val) true∈C at choice
      by_cases left : port (finalBond e.val) false∈C <;> simp_all [side]
    let pick (e : bad) : C := ⟨port (finalBond e.val) (side e),present e⟩
    have inj : Function.Injective pick := by
      intro e f same
      have eq := IsingReferenceMatching.terminal_ports N (a₁:=(e.val,side e)) (a₂:=(f.val,side f)) (congrArg Subtype.val same)
      exact Subtype.ext (congrArg Prod.fst eq)
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective pick inj
  rw [← count]
  refine ⟨lower,?_⟩
  let broken := Finset.univ.filter (fun b => SignedCut.cost G x b≠0)
  let C := broken.image G.left
  have cover : CoversBroken G x C := fun b h => Or.inl (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ b,h⟩))
  have bcount : broken.card=SignedCut.energy G x := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro b _
    have h := unit b
    change (if SignedCut.cost G x b≠0 then 1 else 0)=SignedCut.cost G x b
    split <;> omega
  refine ⟨C,cover,le_antisymm ?_ (lower C cover)⟩
  calc
    C.card≤broken.card := Finset.card_image_le
    _=SignedCut.energy G x := bcount
    _=IsingSignedPatch.logicalEnergy neg s := IsingSignedPatch.lift_energy neg s
    _=bad.card := count.symm

/-- The physical cover parameter is exactly the lifted energy for every
signed pair list, including loops and repeated edges. -/
theorem source_lift_cover (F : Source n m) (s : Fin n→Bool) :
    MinimumCover (graph F) (lift F s) (IsingListPatch.baseline n m+2*sourceEnergy F s) := by
  rw [← IsingListPatch.lift_energy F s]
  change MinimumCover _ _ (IsingSignedPatch.physicalEnergy _ (IsingSignedPatch.lift _))
  rw [IsingSignedPatch.lift_energy]
  exact lift_cover _ _

/-- The center is vertex zero, and edge e joins it to vertex e+1. -/
def star (k : ℕ) : Source (k+2) (k+1) := ⟨fun _ => 0,fun e => e.succ,fun _ => false⟩

def leaf (k : ℕ) := (0 : Fin (k+1)).succ
def atLeaf (k : ℕ) (b : Bool) (v : Fin (k+2)) := b && decide (v=leaf k)

private theorem star_cost (k : ℕ) (b : Bool) (e : Fin (k+1)) :
    SignedCut.cost (SignedCut.ofListSource (star k)) (atLeaf k b) e=if e=0 then (if b then 1 else 0) else 0 := by
  have center : (0 : Fin (k+2))≠leaf k := Fin.succ_ne_zero _ |>.symm
  cases b <;> by_cases eq : e=0 <;>
    simp [SignedCut.cost,SignedCut.ofListSource,star,atLeaf,center,leaf,IsingSignedPatch.edgeCost,HotChain.mismatch,eq]
  exact fun same => eq (Fin.succ_inj.mp (show e.succ=(0 : Fin (k+1)).succ from same))

theorem star_energy (k : ℕ) (b : Bool) : sourceEnergy (star k) (atLeaf k b)=if b then 1 else 0 := by
  change (∑ e,SignedCut.cost (SignedCut.ofListSource (star k)) (atLeaf k b) e)=_
  simp [star_cost]

theorem star_source_cover (k : ℕ) (b : Bool) :
    MinimumCover (SignedCut.ofListSource (star k)) (atLeaf k b) (if b then 1 else 0) := by
  cases b
  · exact ⟨fun _ _ => Nat.zero_le _,∅,fun e h => (h (by simp [star_cost])).elim,rfl⟩
  · constructor
    · intro C cover
      have member := cover 0 (by simp [star_cost])
      obtain h|h := member <;> exact Finset.card_pos.mpr ⟨_,h⟩
    · exact ⟨{0},fun _ _ => Or.inl (Finset.mem_singleton_self _),Finset.card_singleton _⟩

theorem star_baseline (k : ℕ) : IsingListPatch.baseline (k+2) (k+1)=9*(k+1)^2 := by
  rw [IsingListPatch.baseline_formula]
  have size : IsingListPatch.order (k+2) (k+1)=3*(k+1)+1 := by unfold IsingListPatch.order; omega
  rw [size,Nat.add_sub_cancel]
  have eq : (3*(k+1)+1)*(3*(k+1))=9*(k+1)^2+3*(k+1) := by ring
  omega

theorem star_physical_cover (k : ℕ) (b : Bool) :
    MinimumCover (graph (star k)) (lift (star k) (atLeaf k b)) (9*(k+1)^2+(if b then 2 else 0)) := by
  have eq := source_lift_cover (star k) (atLeaf k b)
  rw [star_baseline,star_energy] at eq
  cases b <;> exact eq

theorem repair_leaf (k : ℕ) : sourceWeight (star k) (atLeaf k true) (atLeaf k true)= -1 ∧
    physicalWeight (star k) (atLeaf k true) (lift (star k) (atLeaf k true))= -2 := by
  have cleared : SignedCut.flip (atLeaf k true) (atLeaf k true)=atLeaf k false := by
    funext v
    simp [SignedCut.flip,atLeaf]
  have improves : sourceWeight (star k) (atLeaf k true) (atLeaf k true)= -1 := by
    rw [SignedCutQuotient.source_difference,cleared,star_energy,star_energy]
    decide
  exact ⟨improves,by rw [SignedCutQuotient.lift_weight,improves]; decide⟩

theorem repair_optimal (k : ℕ) :
    SignedCutQuotient.IsMinimum (sourceWeight (star k) (atLeaf k true)) (-1) ∧
      SignedCutQuotient.IsMinimum (physicalWeight (star k) (atLeaf k true)) (-2) := by
  have best : SignedCutQuotient.IsMinimum (sourceWeight (star k) (atLeaf k true)) (-1) := by
    refine ⟨fun u => ?_,atLeaf k true,(repair_leaf k).1⟩
    rw [SignedCutQuotient.source_difference,star_energy]
    simp
  exact ⟨best,(SignedCutQuotient.minimum_iff _ _ _).mpr ⟨-1,best,rfl⟩⟩

end PhysicalPnp.SignedCutQuotientExamples
