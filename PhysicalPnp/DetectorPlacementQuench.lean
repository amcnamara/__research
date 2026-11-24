import PhysicalPnp.DetectorPlacementQuenchGates

/-! A single change of bath temperature suffices to prepare supplied signs with
high probability. There are no hidden controller bits in the Markov state.
The transitions act on the original missed-pulse energy. -/
namespace PhysicalPnp.DetectorPlacement.Quench

open Std.Sat Cooling GibbsBarrier DetectorPlacementGateway
open scoped BigOperators

noncomputable section

def heating (F : CNF (Fin n)) (w : Fin n → Bool) (ids : List (Fin n)) := ids.map (hot F w)

def cooling (F : CNF (Fin n)) (β : ℝ) (w : Fin n → Bool) (ids : List (Fin n)) :=
  ids.map (cold F β w) ++ [finish F β w]

def schedule (F : CNF (Fin n)) (β : ℝ) (w : Fin n → Bool) :=
  heating F w (List.finRange n) ++ cooling F β w (List.finRange n)

theorem stages (F : CNF (Fin n)) (β : ℝ) (w : Fin n → Bool) : (schedule F β w).length=2*n+1 := by
  simp [schedule,heating,cooling]; omega

theorem phase_laws (F : CNF (Fin n)) (β : ℝ) (w : Fin n → Bool) :
    (∀ K ∈ heating F w (List.finRange n), Locality.stable F 0 K ∧ Locality.bounded K 1) ∧
    (∀ K ∈ cooling F β w (List.finRange n), Locality.stable F β K ∧ Locality.bounded K 2) := by
  constructor
  · intro K h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact ⟨hot_stable F w i,hot_bounded F w i⟩
  · intro K h
    rcases List.mem_append.mp h with mem|last
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
      exact ⟨cold_stable F β w i,fun _ _ h=>(cold_bounded F β w i _ _ h).trans (by decide)⟩
    · obtain rfl := List.mem_singleton.mp last
      exact ⟨finish_stable F β w,finish_bounded F β w⟩

theorem layout_ground (F : CNF (Fin n)) (w : Fin n → Bool) :
    layout w ∈ ground F ↔ F.eval w=true := by
  simp only [ground,Finset.mem_filter,allowed,Finset.mem_univ,true_and,layout_size,le_refl,
    loss,DetectorPlacementMeasurement.missed_zero_iff]
  exact (hit_padded F (layout w)).trans (layout_iff F w)

theorem swap_hit (F : CNF (Fin n)) (β : ℝ) (hβ : 0≤β) (w : Fin n→Bool) (A : Finset (Fin n)) :
    scheduled (fun S=>S∈ground F) [finish F β w] (mount w A) =
      if F.eval w=true ∧ A=Finset.univ then 1 else 0 := by
  rw [scheduled,if_neg (mount_outside F w A),finish,metropolis,exchange_average]
  simp only [scheduled,mark,if_neg (mount_outside F w A),mul_zero,zero_add]
  by_cases all : A=Finset.univ
  · subst A
    simp only [full,Equiv.swap_apply_left,layout_ground,and_true]
    by_cases good : F.eval w=true
    · have works := (layout_ground F w).mpr good
      have weight : Locality.weight F β (layout w)=1 := by
        rw [Locality.weight,Balance.detector_weight,if_pos (Finset.mem_filter.mp works).1,
          (Finset.mem_filter.mp works).2,pow_zero]
      have initial : Locality.weight F β (spare w)=factor F β := by
        simpa using mount_weight F β w Finset.univ
      have pos : 0<factor F β := Real.exp_pos _
      have small : factor F β≤1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (by positivity))
      have bound : 1 ≤ 1 / factor F β := (le_div_iff₀ pos).mpr (by simpa using small)
      simp only [good,acceptance,Equiv.swap_apply_left,weight,initial,pos.ne',
        if_false,if_true,not_false_eq_true,min_eq_left bound,mul_one]
    · simp [good]
  · have diffSpare : mount w A≠spare w := fun eq=>all (mount_injective w (show mount w A=mount w Finset.univ from eq))
    have diffLayout : mount w A≠layout w := fun eq=>beacon_layout w (eq ▸ lit w A)
    simp [all,Equiv.swap_apply_of_ne_of_ne diffSpare diffLayout,mount_outside]

theorem cold_completion (F : CNF (Fin n)) (β : ℝ) (hβ : 0≤β) (w : Fin n → Bool)
    (ids : List (Fin n)) (unique : ids.Nodup) (A : Finset (Fin n)) :
    scheduled (fun S=>S∈ground F) (cooling F β w ids) (mount w A) =
      if F.eval w=true ∧ A∪ids.toFinset=Finset.univ then (occupancy F β)^ids.length else 0 := by
  induction ids generalizing A with
  | nil => simpa [cooling] using swap_hit F β hβ w A
  | cons i ids ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp unique
    change scheduled _ (cold F β w i :: cooling F β w ids) _=_
    rw [scheduled,if_neg (mount_outside F w A),cold_draw,ih distinct,ih distinct]
    have absent : A.erase i ∪ ids.toFinset ≠ Finset.univ := by
      intro eq
      have mem : i∈(A.erase i ∪ ids.toFinset) := eq ▸ Finset.mem_univ i
      simp [fresh] at mem
    have same : insert i A ∪ ids.toFinset=A∪(i::ids).toFinset := by
      ext j; simp [or_assoc,or_comm,or_left_comm]
    simp only [absent,and_false,if_false,mul_zero,add_zero,same]
    split <;> simp [pow_succ']

def retained (w x : Fin n → Bool) (ids : List (Fin n)) (A : Finset (Fin n)) :=
  A.filter (fun i=>i∉ids ∨ x i=w i)

theorem hot_transport (F : CNF (Fin n)) (w x : Fin n → Bool) (ids : List (Fin n))
    (unique : ids.Nodup) (A : Finset (Fin n)) (present : ∀i∈ids,i∈A) (tail : List (Kernel (Pattern n))) :
    scheduled (fun S=>S∈ground F) (heating F w ids ++ tail) (mount x A) =
      scheduled (fun S=>S∈ground F) tail (mount x (retained w x ids A)) := by
  induction ids generalizing A with
  | nil => simp [heating,retained]
  | cons i ids ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp unique
    change scheduled _ (hot F w i :: (heating F w ids ++ tail)) _=_
    rw [scheduled,if_neg (mount_outside F x A),hot_draw _ _ _ _ _ (present i List.mem_cons_self)]
    have survivors (j) (mem : j∈ids) : j∈kept w x i A := by
      have old := present j (List.mem_cons_of_mem _ mem)
      have diff : j≠i := fun eq=>fresh (eq ▸ mem)
      unfold kept; split <;> simp_all
    rw [ih distinct _ survivors]
    have same : retained w x ids (kept w x i A)=retained w x (i::ids) A := by
      ext j
      by_cases eq : j=i <;> by_cases matchSign : x i=w i <;> simp_all [retained,kept]
    rw [same]

theorem hot_end (F : CNF (Fin n)) (w x : Fin n → Bool) (tail : List (Kernel (Pattern n))) :
    scheduled (fun S=>S∈ground F) (heating F w (List.finRange n) ++ tail) (spare x) =
      scheduled (fun S=>S∈ground F) tail (mount w (retained w x (List.finRange n) Finset.univ)) := by
  let A := retained w x (List.finRange n) Finset.univ
  have agrees (i : Fin n) (present : i∈A) : x i=w i := by simpa [A,retained] using present
  have same : mount x A=mount w A := by
    unfold mount
    congr 1
    apply Finset.image_congr
    intro i ok
    exact congrArg (fun b => signal (i,b)) (agrees i ok)
  exact (hot_transport F w x (List.finRange n) (List.nodup_finRange n) Finset.univ
    (fun _ _=>Finset.mem_univ _) tail).trans (congrArg _ same)

theorem from_signs (F : CNF (Fin n)) (β : ℝ) (hβ : 0≤β) (w x : Fin n → Bool) :
    scheduled (fun S=>S∈ground F) (schedule F β w) (spare x)=
      if F.eval w=true then (occupancy F β)^n else 0 := by
  rw [schedule,hot_end,cold_completion F β hβ w _ (List.nodup_finRange n)]
  have all : (List.finRange n).toFinset=Finset.univ := by ext; simp
  simp [all]

/-- Exact first-hit probability under the initial law from the fixed-temperature
lower bound, even when the original formula has other satisfying assignments. -/
theorem schedule_hit (F : CNF (Fin n)) (β : ℝ) (hβ : 0≤β) (w : Fin n → Bool) :
    Locality.scheduleHit F (schedule F β w) = if F.eval w then (occupancy F β)^n else 0 := by
  rw [Locality.scheduleHit,Locality.start_mass]
  by_cases good : F.eval w=true <;> simp [from_signs F β hβ,Fintype.card_fun,good]

end
end PhysicalPnp.DetectorPlacement.Quench
