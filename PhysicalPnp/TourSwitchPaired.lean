import PhysicalPnp.TourSwitchLaneIndex
import PhysicalPnp.TourSwitchLaneDialogue

/-! Put every switch setting of the disjointness construction on one
fixed graph. Inputs to the truth table are now proposed covers of this
graph. A group contains three sources and changes all three successors
together. -/
namespace PhysicalPnp.TourSwitchPaired

open Equiv Equiv.Perm
open TourSwitchLaneIndex (Bits Block Dot prefixPerm route)
open TourSwitchLaneDialogue (apart)

abbrev Vertex (m : ℕ) := Fin 2 × Dot m
abbrev Pattern (m : ℕ) := Bits m × Bits m

def choice (x : Pattern m) : Fin 2 → Bits m := ![x.1,x.2]
def zero (m : ℕ) : Bits m := fun _ => false

def straight (m : ℕ) : Perm (Vertex m) := TourSwitchLayers.lift ![1,route (zero m)]
def turn (m : ℕ) : Perm (Vertex m) :=
  (Equiv.refl (Fin 2)).prodCongr ((finRotate 3).prodCongr (Equiv.refl (Block m)))

theorem turn_site (l : Fin 2) (a : Fin 3) (i : Block m) :
    turn m (l,a,i)=(l,finRotate 3 a,i) := rfl

theorem turn_moves (u : Vertex m) : turn m u≠u := by
  rintro h
  exact (by decide : ∀ i : Fin 3, finRotate 3 i≠i) u.2.1
    (congrArg (fun v : Vertex m => v.2.1) h)

def step (x : Pattern m) : Perm (Vertex m) :=
  TourSwitchLayers.lift ![prefixPerm x.1,route x.2]

private theorem oriented (y : Bits m) : route y = route (zero m)*prefixPerm y := by
  have h := TourSwitchLaneIndex.disjoint_route y (zero m) (fun _ _ => rfl)
  simpa [zero] using h.symm

theorem step_site (x : Pattern m) (u : Vertex m) :
    step x u = straight m (if choice x u.1 u.2.2 then turn m u else u) := by
  obtain ⟨l,a,i⟩ := u
  fin_cases l
  · cases bit : x.1 i <;> simp [step,choice,straight,turn_site,TourSwitchLayers.lift,
      prefixPerm,TourSwitchLaneIndex.sites,TourSwitchLaneIndex.twist,bit]
  · rw [step]
    change (finRotate 2 1,route x.2 (a,i))=_
    rw [oriented x.2,mul_apply]
    cases bit : x.2 i <;> simp [choice,straight,turn_site,TourSwitchLayers.lift,
      prefixPerm,TourSwitchLaneIndex.sites,TourSwitchLaneIndex.twist,bit]

def graph (m : ℕ) (u v : Vertex m) := decide (v=straight m u ∨ v=straight m (turn m u))
def Cover (p : Perm (Vertex m)) := ∀ u, graph m u (p u)=true

theorem step_cover (x : Pattern m) : Cover (step x) := by
  intro u
  rw [graph,decide_eq_true_eq,step_site]
  cases choice x u.1 u.2.2 <;> simp

theorem step_tour (x : Pattern m) : (step x).IsCycleOn Set.univ ↔ apart x.1 x.2 := by
  rw [step,TourSwitchLayers.tour_iff,TourSwitchLayers.lap_list]
  simpa [List.ofFn_succ,TourSwitchLayers.runList] using
    TourSwitchLaneIndex.route_iff_disjoint x.1 x.2

def flag (p : Perm (Vertex m)) (l : Fin 2) (i : Block m) :=
  decide (p (l,0,i)≠straight m (l,0,i))
def flags (p : Perm (Vertex m)) : Pattern m := (flag p 0,flag p 1)

private theorem choice_flags (p : Perm (Vertex m)) (l : Fin 2) :
    choice (flags p) l=flag p l := by fin_cases l <;> rfl

private theorem changed (x : Pattern m) (u : Vertex m) :
    step x u≠straight m u ↔ choice x u.1 u.2.2=true := by
  rw [step_site]
  cases h : choice x u.1 u.2.2 <;> simp [turn_moves]

theorem flags_step (x : Pattern m) : flags (step x)=x := by
  apply Prod.ext <;> funext i <;> apply Bool.eq_iff_iff.mpr
  · exact decide_eq_true_iff.trans (changed x (0,0,i))
  · exact decide_eq_true_iff.trans (changed x (1,0,i))

private theorem same_group (p : Perm (Vertex m)) (legal : Cover p) (l : Fin 2) (i : Block m) :
    ∀ a : Fin 3, p (l,a,i)≠straight m (l,a,i) ↔ flag p l i=true := by
  let on (a : Fin 3) := p (l,a,i)≠straight m (l,a,i)
  have next (a : Fin 3) (h : on a) : on (finRotate 3 a) := by
    have moved := (of_decide_eq_true (legal (l,a,i))).resolve_left h
    intro fixed
    have same : (l,a,i)=(l,finRotate 3 a,i) :=
      p.injective (moved.trans fixed.symm)
    exact (turn_moves (l,a,i)) same.symm
  have n0 : on 0 → on 1 := next 0
  have n1 : on 1 → on 2 := next 1
  have n2 : on 2 → on 0 := next 2
  intro a
  rw [flag,decide_eq_true_eq]
  change on a ↔ on 0
  fin_cases a
  · rfl
  · exact ⟨fun h => n2 (n1 h),n0⟩
  · exact ⟨n2,fun h => n1 (n0 h)⟩

theorem step_flags (p : Perm (Vertex m)) (legal : Cover p) : step (flags p)=p := by
  apply Equiv.ext
  rintro ⟨l,a,i⟩
  rw [step_site,choice_flags]
  have iff := same_group p legal l i a
  by_cases h : flag p l i=true
  · rw [if_pos h]
    exact ((of_decide_eq_true (legal (l,a,i))).resolve_left (iff.mpr h)).symm
  · rw [if_neg h]
    exact (not_ne_iff.mp (fun neq => h (iff.mp neq))).symm

def covers (m : ℕ) : Pattern m ≃ {p : Perm (Vertex m) // Cover p} where
  toFun x := ⟨step x,step_cover x⟩
  invFun p := flags p.val
  left_inv := flags_step
  right_inv p := Subtype.ext (step_flags p.val p.property)

theorem cover_count (m : ℕ) : Nat.card {p : Perm (Vertex m) // Cover p}=4^(m+1) := by
  rw [←Nat.card_congr (covers m),Nat.card_eq_fintype_card]
  simp only [Pattern,Bits,Block,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [←mul_pow]
  rfl

end PhysicalPnp.TourSwitchPaired
