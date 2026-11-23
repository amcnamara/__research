import PhysicalPnp.IsingPatchDefects
import PhysicalPnp.GibbsPatterns

/-!
Repairs on disjoint storage crosses preserve the pattern on every other
cross. Their energy gains add exactly. For an arbitrary five-site overwrite,
all incident bonds are already covered by the four arms.
-/

namespace PhysicalPnp.IsingPatchDefects

open IsingPatchNetwork (Cable)
open IsingPatchLayout (Spin State Bond ends)
open IsingSignedPatch (physicalEnergy)
open LocalReferenceSpin (Formula)
open IsingTwoTrackVerifier (order energy floor)

set_option synthInstance.maxSize 1024

theorem repair_pattern (neg : Cable N → Bool) (x : State N) (i : Fin (Count N))
    (hit : ∀ j, x (block N i j) = pattern j) :
    physicalEnergy neg x = physicalEnergy neg (repair x i false) + 4 := by
  apply repair_energy
  · simpa [pattern] using hit 0
  · intro j
    simpa [pattern] using hit j.succ

theorem repair_other (x : State N) (i k : Fin (Count N)) (different : k ≠ i) (j : Fin 5) (b : Bool) :
    repair x i b (block N k j) = x (block N k j) := by
  apply Function.update_of_ne
  intro same
  have eq : (k,j) = (i,0) := (disjoint N) (show block N k j = block N i 0 from same)
  exact different (congrArg Prod.fst eq)

def repairList : List (Fin (Count N)) → State N → State N
  | [],x => x
  | i::is,x => repairList is (repair x i false)

theorem repairList_energy (neg : Cable N → Bool) (is : List (Fin (Count N))) (x : State N)
    (unique : is.Nodup) (hits : ∀ i ∈ is, ∀ j, x (block N i j) = pattern j) :
    physicalEnergy neg x = physicalEnergy neg (repairList is x) + 4*is.length := by
  induction is generalizing x with
  | nil => simp [repairList]
  | cons i is ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    have again (k : Fin (Count N)) (hk : k ∈ is) (j : Fin 5) :
        repair x i false (block N k j) = pattern j := by
      have different : k ≠ i := fun h => fresh (h ▸ hk)
      rw [repair_other x i k different]
      exact hits k (List.mem_cons_of_mem _ hk) j
    have first := repair_pattern neg x i (hits i List.mem_cons_self)
    have rest := ih (repair x i false) tail again
    simp only [repairList,List.length_cons]
    omega

def defects (x : State N) := Finset.univ.filter (fun i : Fin (Count N) => ∀ j, x (block N i j) = pattern j)

def repairAll (x : State N) := repairList ((defects x).sort (· ≤ ·)) x

theorem simultaneous (neg : Cable N → Bool) (x : State N) :
    physicalEnergy neg x = physicalEnergy neg (repairAll x) + 4*(defects x).card := by
  unfold repairAll
  rw [← Finset.length_sort (· ≤ ·)]
  apply repairList_energy _ _ _ (Finset.sort_nodup _ _)
  intro i hi
  exact (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hi)).2

theorem counted_floor (F : Formula d) (x : IsingTwoTrackVerifier.State F) :
    floor F + 4*(defects x).card ≤ energy F x := by
  have eq := simultaneous (IsingListPatch.cableSign (IsingTwoTrackVerifier.source F)) x
  change energy F x = energy F (repairAll x) + 4*(defects x).card at eq
  rw [eq]
  exact Nat.add_le_add_right (IsingSoftWitnessPins.floor_le F _) _

private def armBonds (neg : Cable N → Bool) (i : Fin (Count N)) := Finset.univ.biUnion
  (fun j : Fin 4 => GibbsPatterns.neighbors (SignedCut.ofPatch neg) (block N i j.succ))

private theorem covered (neg : Cable N → Bool) (i : Fin (Count N)) (j : Fin 5) (e : Bond N)
    (touch : (ends e).1 = block N i j ∨ (ends e).2 = block N i j) : e ∈ armBonds neg i := by
  have via (a : Fin 4) (arm : (ends e).1 = block N i a.succ ∨ (ends e).2 = block N i a.succ) :
      e ∈ armBonds neg i :=
    Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,arm⟩⟩
  cases j using Fin.cases with
  | zero => obtain ⟨a,h⟩ := center_has_arm i e touch; exact via a h
  | succ a => exact via a touch

theorem touched (neg : Cable N → Bool) (i : Fin (Count N)) (bits : Fin 5 → Bool) :
    (GibbsPatterns.incident (SignedCut.ofPatch neg) (GibbsPatterns.ofEmbedding (block N i) bits).sites).card ≤ 16 := by
  have sub : GibbsPatterns.incident (SignedCut.ofPatch neg) (GibbsPatterns.ofEmbedding (block N i) bits).sites ⊆
      armBonds neg i := by
    intro e he
    rcases (Finset.mem_filter.mp he).2 with left|right
    · obtain ⟨j,_,eq⟩ := Finset.mem_map.mp left
      exact covered neg i j e (.inl eq.symm)
    · obtain ⟨j,_,eq⟩ := Finset.mem_map.mp right
      exact covered neg i j e (.inr eq.symm)
  calc
    _ ≤ (armBonds neg i).card := Finset.card_le_card sub
    _ ≤ ∑ j : Fin 4, (GibbsPatterns.neighbors (SignedCut.ofPatch neg) (block N i j.succ)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin 4, 4 := Finset.sum_le_sum (fun j _ => IsingPatchLayout.degree (block N i j.succ))
    _ = 16 := by simp

/-- Replacing the pattern can increase the physical energy by at most sixteen
for any requested five bits and any exterior. -/
theorem overwrite_le (neg : Cable N → Bool) (i : Fin (Count N)) (bits : Fin 5 → Bool) (x : State N) :
    physicalEnergy neg ((GibbsPatterns.ofEmbedding (block N i) bits).overwrite x) ≤ physicalEnergy neg x + 16 :=
  (GibbsPatterns.overwrite_energy (SignedCut.ofPatch neg) _ x).trans (Nat.add_le_add_left (touched neg i bits) _)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 300000 in
/-- The bound of sixteen is sharp even for all-positive couplings and the
specific defect pattern. This tile is interior to the first of two patches. -/
theorem overwrite_sharp : ∃ i : Fin (Count 2), ∃ x : State 2,
    physicalEnergy (fun _ => false) ((GibbsPatterns.ofEmbedding (block 2 i) pattern).overwrite x) =
      physicalEnergy (fun _ => false) x + 16 := by
  refine ⟨numbering 2 (0,1,0),fun _ => true,?_⟩
  decide +kernel

/-- One record per declared variable, clause, and literal, plus one. -/
def size (F : Formula d) := d + F.length + LocalReferenceSpin.literalCount F + 1

theorem order_from_formula (F : Formula d) : 4*(size F)^2 ≤ order F := by
  have rows : 2*size F ≤ PlanarVerifierReadout.rows F + 1 := by
    rw [PlanarVerifierReadout.rows,LocalReferenceSpin.spin_count]
    unfold size
    omega
  have cols : 2*size F ≤ PlanarVerifierReadout.columns F + 1 := by
    rw [PlanarVerifierReadout.columns,LocalReferenceSpin.factor_count]
    unfold size
    omega
  calc
    _ = (2*size F)*(2*size F) := by ring
    _ ≤ (PlanarVerifierReadout.rows F + 1)*(PlanarVerifierReadout.columns F + 1) := Nat.mul_le_mul rows cols
    _ ≤ order F := by
      unfold IsingTwoTrackVerifier.order IsingListPatch.order IsingSelectorRecords.n PlanarVerifierReadout.cells
      omega

theorem count_from_formula (F : Formula d) : 64*(size F)^6 ≤ Count (order F) := calc
  _ = (4*(size F)^2)^3 := by ring
  _ ≤ (order F)^3 := Nat.pow_le_pow_left (order_from_formula F) 3
  _ = _ := by unfold Count; ring

/-- The count grows at least as the three-quarter power of the layout area. -/
theorem area_count (N : ℕ) : (Fintype.card (IsingPatchLayout.Rectangle N))^3 ≤ 45^3*(Count N)^4 := by
  by_cases h : N = 0
  · subst N
    simp [IsingPatchLayout.area,Count]
  · calc
      _ ≤ (45*N^4)^3 := Nat.pow_le_pow_left (IsingSpatialWitness.area_bound N (Nat.pos_of_ne_zero h)) 3
      _ = _ := by unfold Count; ring

end PhysicalPnp.IsingPatchDefects
