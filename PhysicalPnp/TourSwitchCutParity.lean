import PhysicalPnp.TourSwitchMergeCut
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two

/-! Parity of vertex cuts consistent with a single specified successor
permutation. The root is always colored false, so a full cycle permits one
coloring. For multiple cycles a flip outside the root's orbit pairs all
consistent colorings. This specializes the consistent-cut argument of Cygan
et al., *Solving connectivity problems parameterized by treewidth in single
exponential time*, https://arxiv.org/abs/1103.0534. -/
namespace PhysicalPnp.TourSwitchCutParity

open Equiv Equiv.Perm
open private constant_on_orbit from PhysicalPnp.TourSwitchMergeCut

abbrev Color (n : ℕ) := Fin n → Bool

def paint (c : Color n) : Fin (n+1) → Bool := Fin.cases false c

@[simp] theorem paint_zero (c : Color n) : paint c 0=false := rfl

@[simp] theorem paint_succ (c : Color n) (i : Fin n) : paint c i.succ=c i := rfl

def Consistent (p : Perm (Fin (n+1))) (c : Color n) : Prop :=
  ∀ i, paint c (p i)=paint c i

instance (p : Perm (Fin (n+1))) (c : Color n) : Decidable (Consistent p c) := by
  unfold Consistent; infer_instance

def weight (p : Perm (Fin (n+1))) (c : Color n) : ZMod 2 :=
  if Consistent p c then 1 else 0

theorem weight_eq_one (p : Perm (Fin (n+1))) (c : Color n) : weight p c=1 ↔ Consistent p c := by
  by_cases h : Consistent p c <;> simp [weight,h]

/-- Edgewise tests supply the factors in the consistency indicator. -/
theorem weight_eq_prod (p : Perm (Fin (n+1))) (c : Color n) : weight p c =
    ∏ i, if paint c (p i)=paint c i then (1 : ZMod 2) else 0 := by
  by_cases h : Consistent p c
  · simp [weight,h,show ∀ i, paint c (p i)=paint c i from h]
  · obtain ⟨i,ne⟩ := not_forall.mp h
    rw [weight,if_neg h]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg ne)).symm

theorem consistent_cycle (p : Perm (Fin (n+1))) (full : p.IsCycleOn Set.univ) (c : Color n) :
    Consistent p c ↔ c=fun _=>false := by
  constructor
  · intro good
    exact funext fun i=>constant_on_orbit p (paint c) good
      ((TourSwitchMerge.tour_iff p).mp full i.succ 0)
  · rintro rfl
    have zero (i : Fin (n+1)) : paint (fun _=>false) i=false := Fin.cases rfl (fun _=>rfl) i
    exact fun i=>(zero (p i)).trans (zero i).symm

private def home (p : Perm (Fin (n+1))) (i : Fin (n+1)) : Bool :=
  (TourSwitchMerge.walk (TourSwitchMerge.initial p) i (n+1) 0).value

private theorem home_iff (p : Perm (Fin (n+1))) (i : Fin (n+1)) :
    home p i=true ↔ p.SameCycle 0 i :=
  TourSwitchMerge.walk_orbit _ p (TourSwitchMerge.initial_stores p) 0 i

private theorem home_step (p : Perm (Fin (n+1))) (i : Fin (n+1)) : home p (p i)=home p i :=
  Bool.eq_iff_iff.mpr ((home_iff p (p i)).trans (sameCycle_apply_right.trans (home_iff p i).symm))

private def flip (p : Perm (Fin (n+1))) (c : Color n) : Color n :=
  fun i=> if home p i.succ then c i else !(c i)

private theorem paint_flip (p : Perm (Fin (n+1))) (c : Color n) (i : Fin (n+1)) :
    paint (flip p c) i = if home p i then paint c i else !(paint c i) := by
  refine Fin.cases ?_ (fun _=>rfl) i
  simp [(home_iff p 0).mpr SameCycle.rfl]

private theorem twice (p : Perm (Fin (n+1))) (c : Color n) : flip p (flip p c)=c := by
  funext i
  cases h : home p i.succ <;> simp [flip,h]

private theorem invariant (p : Perm (Fin (n+1))) (c : Color n) : weight p (flip p c)=weight p c := by
  have forward (w : Color n) (good : Consistent p w) : Consistent p (flip p w) := by
    intro i
    rw [paint_flip,paint_flip,home_step,good i]
  have both : Consistent p (flip p c) ↔ Consistent p c :=
    ⟨fun h=>twice p c ▸ forward (flip p c) h,forward c⟩
  simp only [weight,both]

private theorem fixed_free (p : Perm (Fin (n+1))) (bad : ¬p.IsCycleOn Set.univ) (c : Color n) :
    flip p c≠c := by
  intro fixed
  have all (i : Fin (n+1)) : home p i=true := by
    cases h : home p i with
    | true => rfl
    | false =>
      have hbit := congrArg (fun d=>paint d i) fixed
      change paint (flip p c) i=paint c i at hbit
      rw [paint_flip,h] at hbit
      cases b : paint c i <;> simp [b] at hbit
  exact bad ((TourSwitchMerge.tour_iff p).mpr (fun a b=>
    ((home_iff p a).mp (all a)).symm.trans ((home_iff p b).mp (all b))))

open Classical in
theorem tour_parity (p : Perm (Fin (n+1))) : (∑ c : Color n, weight p c) =
    if p.IsCycleOn Set.univ then 1 else 0 := by
  by_cases full : p.IsCycleOn Set.univ
  · simp [weight,consistent_cycle p full,full]
  · rw [if_neg full]
    exact Finset.sum_ninvolution (flip p)
      (fun c=>by rw [invariant]; exact CharTwo.add_self_eq_zero _)
      (fun c _=>fixed_free p full c) (fun _=>Finset.mem_univ _) (twice p)

end PhysicalPnp.TourSwitchCutParity
