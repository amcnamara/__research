import PhysicalPnp.DetectorPlacementLocality

/-! The beacon illuminates all clause and padding pulses while a chosen set of
variable sensors is installed. Each vacant variable costs exactly one pulse. -/
namespace PhysicalPnp.DetectorPlacement.Quench

open Std.Sat Cooling DetectorPlacementMeasurement
open DetectorPlacementMetropolis (toggle)

def mount (w : Fin n → Bool) (A : Finset (Fin n)) : Pattern n :=
  insert beacon (A.image (fun i => signal (i,w i)))

@[simp] theorem mounted (w : Fin n → Bool) (A : Finset (Fin n)) (i : Fin n) (b : Bool) :
    signal (i,b) ∈ mount w A ↔ i∈A ∧ w i=b := by
  simp [mount,signal,beacon]

@[simp] theorem lit (w : Fin n → Bool) (A : Finset (Fin n)) : beacon ∈ mount w A :=
  Finset.mem_insert_self ..

@[simp] theorem dark_anchor (w : Fin n → Bool) (A : Finset (Fin n)) : anchor ∉ mount w A := by
  simp [mount,anchor,beacon,signal]

@[simp] theorem full (w : Fin n → Bool) : mount w Finset.univ=spare w := rfl

theorem mount_size (w : Fin n → Bool) (A : Finset (Fin n)) : (mount w A).card=A.card+1 := by
  have inj : Function.Injective (fun i : Fin n => (Sum.inl (i,w i) : Site n)) :=
    fun _ _ eq => (Prod.mk.inj (Sum.inl.inj eq)).1
  simp [mount,signal,beacon,Finset.card_image_of_injective A inj]

theorem mount_allowed (w : Fin n → Bool) (A : Finset (Fin n)) : mount w A∈allowed n := by
  have h := Finset.card_le_univ A
  simpa [allowed,mount_size] using h

theorem mount_injective (w : Fin n → Bool) : Function.Injective (mount w) := by
  intro A B eq
  ext i
  simpa using congrArg (fun S => signal (i,w i) ∈ S) eq

theorem insert_sign (w : Fin n → Bool) (A : Finset (Fin n)) (i : Fin n) :
    insert (signal (i,w i)) (mount w A) = mount w (insert i A) := by
  simp [mount,Finset.insert_comm]

theorem erase_sign (w : Fin n → Bool) (A : Finset (Fin n)) (i : Fin n) :
    (mount w A).erase (signal (i,w i)) = mount w (A.erase i) := by
  ext s
  rcases s with ⟨j,b⟩|b
  · change signal (j,b)∈_ ↔ signal (j,b)∈_
    by_cases eq : i=j
    · subst i; simp [signal,mount,beacon,eq_comm]; tauto
    · simp [signal,mount,beacon,eq,Ne.symm eq]
  · cases b <;> simp [signal,mount,beacon]

theorem toggle_sign (w : Fin n → Bool) (A : Finset (Fin n)) (i : Fin n) :
    toggle (mount w A) (signal (i,w i)) = mount w (toggle A i) := by
  by_cases active : i∈A <;> simp [toggle,active,insert_sign,erase_sign]

theorem pair_apart (w : Fin n → Bool) (A : Finset (Fin n)) (i : Fin n) :
    Disjoint (pair i) (mount w A) ↔ i∉A := by
  rw [←not_iff_not, Finset.not_disjoint_iff_nonempty_inter, pair_hit]
  cases h : w i <;> simp [h]

theorem vacant_count (A : Finset (Fin n)) :
    ((List.finRange n).filter (fun i=>decide (i∉A))).length=n-A.card := by
  rw [←List.toFinset_card_of_nodup (List.nodup_finRange n |>.filter _)]
  have eq : ((List.finRange n).filter (fun i=>decide (i∉A))).toFinset=Aᶜ := by
    ext i; simp
  rw [eq,Finset.card_compl,Fintype.card_fin]

theorem mount_misses (F : CNF (Fin n)) (w : Fin n → Bool) (A : Finset (Fin n)) :
    loss F (mount w A) = (n-A.card)+1 := by
  have anchorMiss : Disjoint ({anchor} : Pattern n) (mount w A) := by simp
  have clauseLit (c : CNF.Clause (Fin n)) : ¬Disjoint (row c) (mount w A) :=
    fun h => Finset.disjoint_left.mp h (Finset.mem_insert_self ..) (lit w A)
  have fillerLit : ¬Disjoint (filler : Pattern n) (mount w A) :=
    fun h => Finset.disjoint_left.mp h (by simp [filler] : beacon ∈ (filler : Pattern n)) (lit w A)
  simp [loss,missed,padded,patterns,List.filter_map,Function.comp_def,anchorMiss,
    clauseLit,fillerLit,pair_apart]
  simpa using vacant_count A

theorem mount_outside (F : CNF (Fin n)) (w : Fin n → Bool) (A : Finset (Fin n)) :
    mount w A ∉ ground F := by
  intro inside
  have zero := (Finset.mem_filter.mp inside).2
  rw [mount_misses] at zero
  omega

theorem mount_weight (F : CNF (Fin n)) (β : ℝ) (w : Fin n → Bool) (A : Finset (Fin n)) :
    Locality.weight F β (mount w A) = factor F β^((n-A.card)+1) := by
  rw [Locality.weight,Balance.detector_weight,if_pos (mount_allowed ..),mount_misses]

theorem hole_ratio (F : CNF (Fin n)) (β : ℝ) (w : Fin n → Bool) (A : Finset (Fin n))
    (i : Fin n) (hole : i∉A) :
    Locality.weight F β (mount w A) = factor F β * Locality.weight F β (mount w (insert i A)) := by
  have cap := Finset.card_le_univ (insert i A)
  rw [Fintype.card_fin,Finset.card_insert_of_not_mem hole] at cap
  simp only [mount_weight,Finset.card_insert_of_not_mem hole]
  rw [show n-A.card+1=(n-(A.card+1)+1)+1 by omega,pow_succ']

end PhysicalPnp.DetectorPlacement.Quench
