import PhysicalPnp.TourSwitchThree

/-! Global covers of a three-lane ring are in bijection with one independent
bit per layer. On the positive-sign family, fixing every bit except the
first always leaves at least one tour. A single forbidden transposition
has the opposite global sign with exactly as many covers. -/
namespace PhysicalPnp.TourSwitchLayerCounts

open Equiv Equiv.Perm TourSwitchLayers TourSwitchThree
open private thirds from PhysicalPnp.TourSwitchThree

abbrev Bits (n : ℕ) := Fin n → Bool
def pick (f : Fin k → Local) (x : Bits k) (i : Fin k) : Local :=
  if x i then second (f i) else first (f i)

theorem first_ne (f : Local) : first f ≠ second f := by
  intro same
  exact (by decide : finRotate 3≠(finRotate 3)⁻¹) (mul_left_cancel same)

private theorem picks (f : Fin k → Local) (x : Bits k) (i : Fin k) :
    pick f x i=first (f i) ∨ pick f x i=second (f i) := by
  cases h : x i <;> simp [pick,h]

def configuration (f : Fin (m+1) → Local) (x : Bits (m+1)) : Perm (Vertex m) := lift (pick f x)

theorem configuration_cover (f : Fin (m+1) → Local) (x : Bits (m+1)) : Cover f (configuration f x) :=
  lift_cover f _ (picks f x)

theorem configuration_injective (f : Fin (m+1) → Local) : Function.Injective (configuration f) := by
  intro x y equal
  funext i
  have loc : pick f x i=pick f y i := Equiv.ext (fun a => congrArg Prod.snd (Equiv.congr_fun equal (i,a)))
  cases hx : x i <;> cases hy : y i <;> simp_all [pick,first_ne,Ne.symm (first_ne _)]

noncomputable def coding (f : Fin (m+1) → Local) : Bits (m+1) ≃ {p // Cover f p} := by
  apply Equiv.ofBijective (fun x => (⟨configuration f x,configuration_cover f x⟩ : {p // Cover f p}))
  refine ⟨fun _ _ h => configuration_injective f (congrArg Subtype.val h),?_⟩
  rintro ⟨p,valid⟩
  obtain ⟨g,rfl,options⟩ := extract valid
  let b (i) := decide (g i=second (f i))
  refine ⟨b,Subtype.ext (congrArg lift (funext (fun i => ?_)))⟩
  rcases options i with h|h <;> simp [pick,b,h,first_ne]

theorem cover_count (f : Fin (m+1) → Local) : Nat.card {p // Cover f p}=2^(m+1) := by
  rw [←Nat.card_congr (coding f)]
  simp [Bits,Nat.card_eq_fintype_card]

def positive (m : ℕ) : Fin (m+1) → Local := fun _ => 1
def negative (m : ℕ) : Fin (m+1) → Local := Fin.cons (Equiv.swap (0 : Lane) 1) (fun _ => 1)

private theorem run_ones (k : ℕ) : runList (List.replicate k (1 : Local))=1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,runList,ih]

theorem positive_lap (m : ℕ) : lap (positive m)=1 := by
  rw [lap_list]
  simpa [positive] using run_ones (m+1)

theorem negative_lap (m : ℕ) : lap (negative m)=Equiv.swap (0 : Lane) 1 := by
  simp [lap_list,negative,List.ofFn_succ,runList,run_ones]

theorem positive_tour (m : ℕ) : Tour (positive m) := by simp [tour_iff_sign,positive_lap]
theorem negative_no_tour (m : ℕ) : ¬Tour (negative m) := by
  rw [tour_iff_sign,negative_lap]
  decide

theorem matching_cover_counts (m : ℕ) :
    Nat.card {p // Cover (positive m) p}=2^(m+1) ∧ Nat.card {p // Cover (negative m) p}=2^(m+1) :=
  ⟨cover_count _,cover_count _⟩

abbrev Touring (f : Fin (m+1) → Local) := {p // Cover f p ∧ p.IsCycleOn Set.univ}

private theorem first_matters (f : Fin (m+1) → Local) (tail : Bits m) :
    lap (pick f (Fin.cons false tail)) ≠ lap (pick f (Fin.cons true tail)) := by
  simp [lap_list,List.ofFn_succ,runList,pick,first_ne]

theorem complete_head (f : Fin (m+1) → Local) (even : sign (lap f)=1) (tail : Bits m) :
    ∃b,(configuration f (Fin.cons b tail)).IsCycleOn Set.univ := by
  by_contra! fail
  have identity (b : Bool) : lap (pick f (Fin.cons b tail))=1 := by
    by_contra ne
    have good := (thirds _).2.1.mpr ⟨(same_sign f _ (picks f _)).trans even,ne⟩
    exact fail b ((TourSwitchLayers.tour_iff _).mpr ((moves_iff _).mp good))
  exact first_matters f tail ((identity false).trans (identity true).symm)

theorem tour_lower (f : Fin (m+1) → Local) (even : sign (lap f)=1) : 2^m ≤ Nat.card (Touring f) := by
  classical
  choose b hit using complete_head f even
  let put (tail : Bits m) : Touring f :=
    ⟨configuration f (Fin.cons (b tail) tail),configuration_cover f (Fin.cons (b tail) tail),hit tail⟩
  have inj : Function.Injective put := by
    intro x y h
    have bits := configuration_injective f (congrArg Subtype.val h)
    funext i
    simpa using congrFun bits i.succ
  have h := Nat.card_le_card_of_injective put inj
  have count : Nat.card (Bits m)=2^m := by simp [Bits,Nat.card_eq_fintype_card]
  rw [←count]
  exact h

theorem matched_tours (m : ℕ) :
    2^m ≤ Nat.card (Touring (positive m)) ∧ Nat.card (Touring (negative m))=0 := by
  refine ⟨tour_lower _ (by simp [positive_lap]),?_⟩
  haveI : IsEmpty (Touring (negative m)) := ⟨fun p => negative_no_tour m ⟨p.val,p.property⟩⟩
  simp

end PhysicalPnp.TourSwitchLayerCounts
