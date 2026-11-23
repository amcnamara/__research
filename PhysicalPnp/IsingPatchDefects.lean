import PhysicalPnp.IsingSoftWitnessPins
import PhysicalPnp.IsingImprovementRadius

/-!
The physical two-track layout contains a five-site cross in each four-by-four
storage tile of each patch. A center opposite its four neighbors carries four
removable unit costs, independent of every cable sign and exterior spin.
-/

namespace PhysicalPnp.IsingPatchDefects

open IsingPatchNetwork (width Cable)
open IsingPatchLayout (Spin State Store Side Bond ends)
open IsingSignedPatch (physicalEnergy bondCost)
open LocalReferenceSpin (Formula)
open IsingTwoTrackVerifier (order energy floor)

set_option synthInstance.maxSize 1024

abbrev Tile (N : ℕ) := Fin N × Fin N × Fin N
abbrev Count (N : ℕ) := N*(N*N)

def numbering (N : ℕ) : Tile N ≃ Fin (Count N) :=
  ((Equiv.refl (Fin N)).prodCongr finProdFinEquiv).trans finProdFinEquiv

theorem block_count (N : ℕ) : Fintype.card (Fin (Count N)) = N^3 := by simp [Count]; ring

private def stepIndex (a : Fin N) (h : Fin 4) : Fin (width N) :=
  ⟨4*a.val+h.val,by have := a.isLt; have := h.isLt; unfold width; omega⟩

private def position (a : Fin N) (h : Fin 4) : Side N := (stepIndex a h).castSucc

private def offsets : Fin 5 → Fin 4 × Fin 4 := ![(1,2),(1,1),(1,3),(0,2),(2,2)]

private theorem offset_injective : Function.Injective offsets := by decide

private theorem position_injective {a b : Fin N} {h j : Fin 4} (eq : position a h = position b j) :
    a = b ∧ h = j := by
  have same := congrArg Fin.val eq
  change 4*a.val+h.val = 4*b.val+j.val at same
  have := h.isLt
  have := j.isLt
  exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩

private def site (t : Tile N) (j : Fin 5) : Spin N :=
  .inl (t.1,position t.2.1 (offsets j).1,position t.2.2 (offsets j).2)

private theorem site_injective : Function.Injective (fun p : Tile N × Fin 5 => site p.1 p.2) := by
  rintro ⟨⟨a,b,c⟩,i⟩ ⟨⟨u,v,w⟩,j⟩ eq
  have h := Sum.inl.inj eq
  have patch := congrArg (fun z : Store N => z.1) h
  have row := position_injective (congrArg (fun z : Store N => z.2.1) h)
  have col := position_injective (congrArg (fun z : Store N => z.2.2) h)
  exact Prod.ext (Prod.ext patch (Prod.ext row.1 col.1)) (offset_injective (Prod.ext row.2 col.2))

private theorem site_pair {u v : Tile N} {i j : Fin 5} (same : site u i = site v j) : (u,i) = (v,j) := by
  apply site_injective
  exact same

/-- Site zero is the middle. Sites one through four are left, right, up, down. -/
def block (N : ℕ) (i : Fin (Count N)) : Fin 5 ↪ Spin N where
  toFun := site ((numbering N).symm i)
  inj' := fun _ _ h => congrArg Prod.snd (site_pair h)

theorem block_label (N : ℕ) (i : Fin (Count N)) (j : Fin 5) :
    IsingSpatialWitness.label (block N i j) = ((numbering N).symm i).1 := rfl

theorem disjoint (N : ℕ) : Function.Injective (fun p : Fin (Count N) × Fin 5 => block N p.1 p.2) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ eq
  have h := site_pair (u := (numbering N).symm i) (v := (numbering N).symm j) (i := a) (j := b) eq
  exact Prod.ext ((numbering N).symm.injective (congrArg Prod.fst h)) (congrArg (fun q : Tile N × Fin 5 => q.2) h)

/-- All five sites avoid the entire boundary column read by patch-majority decoders. -/
theorem block_ne_boundary (N : ℕ) (i : Fin (Count N)) (j : Fin 5) (p : Fin N) (r : Side N) :
    block N i j ≠ IsingImprovementRadius.boundary p r := by
  intro same
  have h := congrArg (fun q : Store N => q.2.2.val) (Sum.inl.inj same)
  change 4*((numbering N).symm i).2.2.val + (offsets j).2.val = 0 at h
  have positiveColumn : 0 < (offsets j).2.val := by fin_cases j <;> decide
  omega

def pattern (j : Fin 5) := decide (j = 0)

private def tileSpoke (t : Tile N) : Fin 4 → Bond N :=
  ![.inl (t.1,position t.2.1 1,stepIndex t.2.2 1),
    .inl (t.1,position t.2.1 1,stepIndex t.2.2 2),
    .inr (.inl (t.1,stepIndex t.2.1 0,position t.2.2 2)),
    .inr (.inl (t.1,stepIndex t.2.1 1,position t.2.2 2))]

private def spoke (i : Fin (Count N)) := tileSpoke ((numbering N).symm i)

@[simp] private theorem next_zero (a : Fin N) : (stepIndex a 0).succ = position a 1 := by
  apply Fin.ext
  change 4*a.val+0+1 = 4*a.val+1
  omega

@[simp] private theorem next_one (a : Fin N) : (stepIndex a 1).succ = position a 2 := by
  apply Fin.ext
  change 4*a.val+1+1 = 4*a.val+2
  omega

@[simp] private theorem next_two (a : Fin N) : (stepIndex a 2).succ = position a 3 := by
  apply Fin.ext
  change 4*a.val+2+1 = 4*a.val+3
  omega

private theorem step_ne_one (a : Fin N) : stepIndex a 1 ≠ stepIndex a 2 := by
  intro eq
  have := congrArg Fin.val eq
  change 4*a.val+1 = 4*a.val+2 at this
  omega

private theorem step_ne (a : Fin N) : stepIndex a 0 ≠ stepIndex a 1 := by
  intro eq
  have := congrArg Fin.val eq
  change 4*a.val+0 = 4*a.val+1 at this
  omega

private theorem spoke_injective (i : Fin (Count N)) : Function.Injective (spoke i) := by
  intro a b eq
  fin_cases a <;> fin_cases b <;> simp [spoke,tileSpoke,step_ne,Ne.symm (step_ne _),step_ne_one,Ne.symm (step_ne_one _)] at eq ⊢

private theorem endpoints (i : Fin (Count N)) (k : Fin 4) :
    ends (spoke i k) = if k.val % 2 = 0 then (block N i k.succ,block N i 0)
      else (block N i 0,block N i k.succ) := by
  fin_cases k <;> simp [spoke,tileSpoke,ends,block,site,offsets] <;> rfl

private theorem positive (neg : Cable N → Bool) (i : Fin (Count N)) (k : Fin 4) :
    IsingSignedPatch.negative neg (spoke i k) = false := by fin_cases k <;> rfl

private def star (i : Fin (Count N)) := Finset.univ.image (spoke i)

private theorem star_card (i : Fin (Count N)) : (star i).card = 4 := by
  simp [star,Finset.card_image_of_injective _ (spoke_injective i)]

private def incident (a : Spin N) : Finset (Bond N) :=
  Finset.univ.filter fun e => (ends e).1=a ∨ (ends e).2=a

private theorem at_center (i : Fin (Count N)) : incident (block N i 0) = star i := by
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
    simp only [incident,Finset.mem_filter,Finset.mem_univ,true_and,endpoints]
    split <;> simp
  · rw [star_card]
    exact IsingPatchLayout.degree _

/-- Every bond touching the center also touches one of the four arms. -/
theorem center_has_arm (i : Fin (Count N)) (e : Bond N)
    (touch : (ends e).1 = block N i 0 ∨ (ends e).2 = block N i 0) :
    ∃ j : Fin 4, (ends e).1 = block N i j.succ ∨ (ends e).2 = block N i j.succ := by
  have he : e ∈ incident (block N i 0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,touch⟩
  rw [at_center] at he
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
  refine ⟨j,?_⟩
  rw [endpoints]
  split <;> simp

def repair (x : State N) (i : Fin (Count N)) (b : Bool) : State N :=
  Function.update x (block N i 0) b

private theorem bond_repair (neg : Cable N → Bool) (x : State N) (i : Fin (Count N)) (b : Bool)
    (center : x (block N i 0) = !b) (arms : ∀ j : Fin 4, x (block N i j.succ) = b) (e : Bond N) :
    bondCost neg x e = bondCost neg (repair x i b) e + if e ∈ star i then 1 else 0 := by
  by_cases h : e ∈ star i
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    have away : block N i j.succ ≠ block N i 0 := fun eq => Fin.succ_ne_zero _ ((block N i).injective eq)
    have atCenter : repair x i b (block N i 0) = b := Function.update_self _ _ _
    have atArm : repair x i b (block N i j.succ) = b := (Function.update_of_ne away _ _).trans (arms j)
    by_cases side : j.val % 2 = 0 <;> cases b <;>
      simp [h,bondCost,positive,endpoints,side,atCenter,atArm,center,arms j,
        IsingSignedPatch.edgeCost,HotChain.mismatch]
  · have outside : e ∉ incident (block N i 0) := by simpa only [at_center] using h
    have miss : (ends e).1 ≠ block N i 0 ∧ (ends e).2 ≠ block N i 0 := by simpa [incident] using outside
    simp [h,bondCost,repair,Function.update_of_ne miss.1,Function.update_of_ne miss.2]

/-- The four broken unit bonds are the exact energy difference. This holds
for either polarity of the center, all exterior states and all cable signs. -/
theorem repair_energy (neg : Cable N → Bool) (x : State N) (i : Fin (Count N)) (b : Bool)
    (center : x (block N i 0) = !b) (arms : ∀ j : Fin 4, x (block N i j.succ) = b) :
    physicalEnergy neg x = physicalEnergy neg (repair x i b) + 4 := by
  unfold physicalEnergy
  rw [Finset.sum_congr rfl (fun e _ => bond_repair neg x i b center arms e),Finset.sum_add_distrib]
  simp [star_card]

theorem verifier_repair (F : Formula d) (x : IsingTwoTrackVerifier.State F) (i : Fin (Count (order F)))
    (hit : ∀ j, x (block (order F) i j) = pattern j) : energy F x = energy F (repair x i false) + 4 := by
  apply repair_energy (IsingListPatch.cableSign (IsingTwoTrackVerifier.source F))
  · simpa [pattern] using hit 0
  · intro j
    simpa [pattern] using hit j.succ

theorem defect_floor (F : Formula d) (x : IsingTwoTrackVerifier.State F) (i : Fin (Count (order F)))
    (hit : ∀ j, x (block (order F) i j) = pattern j) : floor F + 4 ≤ energy F x := by
  rw [verifier_repair F x i hit]
  exact Nat.add_le_add_right (IsingSoftWitnessPins.floor_le F _) 4

theorem not_improving (F : Formula d) (x : IsingTwoTrackVerifier.State F) (i : Fin (Count (order F)))
    (hit : ∀ j, x (block (order F) i j) = pattern j) : ¬ energy F x < energy F (IsingImprovement.reference F) := by
  rw [IsingImprovement.reference_energy]
  have := defect_floor F x i hit
  omega

end PhysicalPnp.IsingPatchDefects
