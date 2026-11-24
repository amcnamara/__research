import PhysicalPnp.DetectorPlacementMetropolis
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds

/-! The difference mask bijects layouts around a target with changed-site
subsets. Each mask in the radius bound is counted once, independent of
the energy, the source or any implementation of a joint update. -/
namespace PhysicalPnp.DetectorPlacement.Neighborhood

open scoped BigOperators symmDiff
open DetectorPlacementMetropolis (toggle chain)
open GibbsBarrier (Kernel)

variable {I : Type*} [DecidableEq I]

def distance (S T : Finset I) := (S ∆ T).card

theorem distance_comm (S T : Finset I) : distance S T = distance T S := by
  rw [distance,distance,symmDiff_comm]

@[simp] theorem distance_self (S : Finset I) : distance S S=0 := by simp [distance]

@[simp] theorem distance_zero (S T : Finset I) : distance S T=0 ↔ S=T := by simp [distance]

theorem toggle_difference (S : Finset I) (i : I) : toggle S i = S ∆ {i} := by
  ext j
  by_cases eq : j=i
  · subst j
    by_cases h : i∈S <;> simp [toggle,Finset.mem_symmDiff,h]
  · by_cases h : i∈S <;> simp [toggle,Finset.mem_symmDiff,h,eq]

theorem toggle_distance (S : Finset I) (i : I) : distance (toggle S i) S=1 := by
  rw [toggle_difference,distance,symmDiff_symmDiff_self']
  simp

variable [Fintype I]

def sphere (T : Finset I) (j : ℕ) : Finset (Finset I) :=
  (Finset.univ.powersetCard j).image (fun d => d ∆ T)

@[simp] theorem mem_sphere (S T : Finset I) (j : ℕ) :
    S ∈ sphere T j ↔ distance S T = j := by
  constructor
  · intro mem
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp mem
    simpa [distance] using (Finset.mem_powersetCard.mp hd).2
  · intro dist
    exact Finset.mem_image.mpr ⟨S ∆ T,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,dist⟩,
      symmDiff_symmDiff_cancel_right _ _⟩

theorem sphere_card (T : Finset I) (j : ℕ) :
    (sphere T j).card = (Fintype.card I).choose j := by
  simp [sphere,Finset.card_image_of_injective _ (symmDiff_left_injective T),Finset.card_powersetCard]

def ball (T : Finset I) (r : ℕ) : Finset (Finset I) := Finset.univ.filter (fun S => distance S T ≤ r)

def punctured (T : Finset I) (r : ℕ) := (ball T r).erase T

@[simp] theorem mem_ball (S T : Finset I) (r : ℕ) : S ∈ ball T r ↔ distance S T ≤ r := by simp [ball]

@[simp] theorem mem_punctured (S T : Finset I) (r : ℕ) :
    S ∈ punctured T r ↔ S ≠ T ∧ distance S T ≤ r := by simp [punctured]

theorem ball_card (T : Finset I) (r : ℕ) :
    (ball T r).card = ∑ j ∈ Finset.range (r+1), (Fintype.card I).choose j := by
  have pieces : ball T r = (Finset.range (r+1)).biUnion (sphere T) := by
    ext S
    simp [Nat.lt_succ_iff]
  rw [pieces,Finset.card_biUnion]
  · simp [sphere_card]
  · intro j _ k _ different
    apply Finset.disjoint_left.mpr
    intro S first second
    exact different (((mem_sphere _ _ _).mp first).symm.trans ((mem_sphere _ _ _).mp second))

theorem punctured_card (T : Finset I) (r : ℕ) :
    (punctured T r).card = ∑ j ∈ Finset.range r, (Fintype.card I).choose (j+1) := by
  rw [punctured,Finset.card_erase_of_mem (by simp),ball_card,Finset.sum_range_succ']
  simp

/-- A uniform coarse bound that also covers an empty set of sites, a zero
radius and radii exceeding the number of sites. -/
theorem ball_bound (T : Finset I) (r : ℕ) : (ball T r).card ≤ (Fintype.card I + 1)^r := by
  let N := Fintype.card I
  rw [ball_card]
  change (∑ j ∈ Finset.range (r+1), N.choose j) ≤ (N+1)^r
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ]
    have last : N.choose (r+1) ≤ (N+1)^r*N :=
      (Nat.choose_le_pow N (r+1)).trans (by
        rw [pow_succ]; exact Nat.mul_le_mul_right N (Nat.pow_le_pow_left (by omega) r))
    exact (Nat.add_le_add ih last).trans_eq (by ring)

theorem punctured_bound (T : Finset I) (r : ℕ) :
    (punctured T r).card + 1 ≤ (Fintype.card I + 1)^r := by
  have count := Finset.card_erase_add_one (s:=ball T r) (a:=T) (by simp)
  exact (show (punctured T r).card+1=(ball T r).card from count).le.trans (ball_bound T r)

/-- Only positive incoming transitions from a different layout contribute. -/
noncomputable def predecessors (K : Kernel (Finset I)) (T : Finset I) :=
  Finset.univ.filter (fun S => S≠T ∧ 0<K.prob S T)

theorem predecessor_count (K : Kernel (Finset I)) (r : ℕ) (T : Finset I)
    (jumps : ∀ S, 0<K.prob S T → distance S T ≤ r) :
    (predecessors K T).card ≤ ∑ j ∈ Finset.range r, (Fintype.card I).choose (j+1) := by
  rw [←punctured_card T r]
  apply Finset.card_le_card
  intro S h
  obtain ⟨different,pos⟩ := (Finset.mem_filter.mp h).2
  exact (mem_punctured S T r).mpr ⟨different,jumps S pos⟩

variable [Nonempty I]

theorem chain_support (valid : Finset I → Prop) [DecidablePred valid] (E : Finset I → ℝ) (β : ℝ)
    {S T : Finset I} (positive : 0 < (chain valid E β).prob S T) : distance S T ≤ 1 := by
  rcases DetectorPlacementMetropolis.local_step valid E β positive with rfl|⟨i,rfl,_,_⟩
  · simp
  · rw [distance_comm,toggle_distance]

theorem one_site_predecessors (valid : Finset I → Prop) [DecidablePred valid] (E : Finset I → ℝ)
    (β : ℝ) (T : Finset I) : (predecessors (chain valid E β) T).card ≤ Fintype.card I := by
  simpa using predecessor_count (chain valid E β) 1 T (fun _ pos => chain_support valid E β pos)

theorem legal_toggle_positive (valid : Finset I → Prop) [DecidablePred valid]
    (E : Finset I → ℝ) (β : ℝ) (S : Finset I) (i : I) (start : valid S) (dest : valid (toggle S i)) :
    0 < (chain valid E β).prob S (toggle S i) := by
  let law := WarmScanCoupling.uniform I
  let update := DetectorPlacementMetropolis.site valid E β
  have coin : 0 < law.p i := by
    change 0 < 1/(Fintype.card I : ℝ)
    positivity
  have moves : 0 < (update i).prob S (toggle S i) := by
    simp [update,DetectorPlacementMetropolis.site,DetectorPlacementMetropolis.toggle_ne,
      DetectorPlacementMetropolis.acceptance,start,dest,Real.exp_pos]
  exact (mul_pos coin moves).trans_le (Finset.single_le_sum (s:=Finset.univ)
    (fun j _ => mul_nonneg (law.nonneg j) ((update j).nonneg S (toggle S i))) (Finset.mem_univ i))

/-- At a saturated budget, every incoming one-site move is a repair of
exactly one absent installed site. Each such repair has positive probability
at finite inverse temperature. -/
theorem saturated_predecessors (E : Finset I → ℝ) (β : ℝ) (k : ℕ) (T : Finset I) (full : T.card=k) :
    (predecessors (chain (fun S : Finset I => S.card≤k) E β) T).card = k := by
  let valid := fun S : Finset I => S.card≤k
  have eq : predecessors (chain valid E β) T = T.image T.erase := by
    ext S
    simp only [predecessors,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · rintro ⟨different,positive⟩
      rcases DetectorPlacementMetropolis.local_step valid E β positive with same|⟨i,moved,ok,_⟩
      · exact (different same.symm).elim
      · have sourceEq : S=toggle T i := by rw [moved,DetectorPlacementMetropolis.toggle_twice]
        have belongs : i∈T := by
          by_contra missing
          change S.card≤k at ok
          simp [sourceEq,toggle,missing,full] at ok
        exact ⟨i,belongs,by simp [sourceEq,toggle,belongs]⟩
    · rintro ⟨i,belongs,rfl⟩
      have recovered : toggle (T.erase i) i=T := by simp [toggle,Finset.insert_erase belongs]
      refine ⟨fun equal => Finset.not_mem_erase i T (by rwa [equal]),?_⟩
      have old : valid (T.erase i) := (Finset.card_le_card (T.erase_subset i)).trans full.le
      have new_ : valid (toggle (T.erase i) i) := recovered.symm ▸ full.le
      have positive := legal_toggle_positive valid E β (T.erase i) i old new_
      rwa [recovered] at positive
  rw [show predecessors (chain (fun S : Finset I => S.card≤k) E β) T = T.image T.erase from eq,
    Finset.card_image_of_injOn T.erase_injOn,full]

end PhysicalPnp.DetectorPlacement.Neighborhood
