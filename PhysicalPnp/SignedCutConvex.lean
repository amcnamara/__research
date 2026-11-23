import PhysicalPnp.SignedCutField
import Mathlib.Analysis.Convex.Function

/-! Convexity of the scalar signed-cut response on a simple interaction
graph. A single broken bond gives a two-coordinate midpoint violation. -/

namespace PhysicalPnp.SignedCutConvex

open SignedCut (Network polarity cost)
open SignedCutCoarea (variation)

def joins (G : Network V E) (i j : V) (e : E) : Prop :=
  (G.left e=i ∧ G.right e=j) ∨ (G.left e=j ∧ G.right e=i)

instance [DecidableEq V] (G : Network V E) (i j : V) (e : E) : Decidable (joins G i j e) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

structure Simple (G : Network V E) : Prop where
  distinct : ∀ e,G.left e≠G.right e
  unique : ∀ e f,joins G (G.left e) (G.right e) f → f=e

def aggregate [Fintype E] [DecidableEq V] (G : Network V E) (x : V→Bool) (i j : V) : ℝ :=
  ∑ e,if joins G i j e then (polarity G x e:ℝ) else 0

def unitBox (V : Type*) := Set.Icc (fun _ : V => (0:ℝ)) (fun _ => 1)

def impulse [DecidableEq V] (i j : V) : ℝ := if j=i then 1 else 0

noncomputable def mid [DecidableEq V] (i j k : V) := (1/2:ℝ)*impulse i k+(1/2:ℝ)*impulse j k

private theorem member [DecidableEq V] (i : V) : impulse i∈unitBox V := by
  constructor <;> intro k <;> by_cases h : k=i <;> simp [impulse,h]

private theorem edge_gap [DecidableEq V] (i j a b : V) (different : i≠j) :
    2*|mid i j a-mid i j b|=|impulse i a-impulse i b|+|impulse j a-impulse j b|-
      2*(if (a=i ∧ b=j) ∨ (a=j ∧ b=i) then 1 else 0) := by
  by_cases ai : a=i <;> by_cases aj : a=j <;> by_cases bi : b=i <;> by_cases bj : b=j <;>
    first | exact False.elim (different (ai.symm.trans aj)) | exact False.elim (different (bi.symm.trans bj)) |
      norm_num [mid,impulse,ai,aj,bi,bj,different,different.symm,abs_of_nonneg (show (0:ℝ)≤1/2 by norm_num)] at *

theorem midpoint_gap [Fintype E] [DecidableEq V] (G : Network V E) (x : V→Bool) (i j : V) (different : i≠j) :
    2*variation G x (mid i j)=variation G x (impulse i)+variation G x (impulse j)-2*aggregate G x i j := by
  have term (e : E) : 2*((polarity G x e:ℝ)*|mid i j (G.left e)-mid i j (G.right e)|)=
      ((polarity G x e:ℝ)*|impulse i (G.left e)-impulse i (G.right e)|+
       (polarity G x e:ℝ)*|impulse j (G.left e)-impulse j (G.right e)|)-
      2*(if joins G i j e then (polarity G x e:ℝ) else 0) := by
    have h := congrArg ((polarity G x e:ℝ)*·) (edge_gap i j (G.left e) (G.right e) different)
    change _=_*(_-2*(if joins G i j e then 1 else 0)) at h
    by_cases link : joins G i j e <;> simp only [link,if_true,if_false,mul_zero,mul_one] at h ⊢ <;> linarith only [h]
  have sum := Finset.sum_congr (rfl : (Finset.univ:Finset E)=_) (fun e _ => term e)
  simpa only [variation,aggregate,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] using sum

theorem convex_pair [Fintype E] [DecidableEq V] (G : Network V E) (x : V→Bool)
    (convex : ConvexOn ℝ (unitBox V) (variation G x)) {i j : V} (different : i≠j) : 0≤aggregate G x i j := by
  have h := convex.2 (member i) (member j) (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num)
    (show (1/2:ℝ)+1/2=1 by norm_num)
  change variation G x (mid i j)≤1/2*variation G x (impulse i)+1/2*variation G x (impulse j) at h
  linarith only [h,midpoint_gap G x i j different]

theorem simple_aggregate [Fintype E] [DecidableEq V] (G : Network V E) (simple : Simple G) (x : V→Bool) (e : E) :
    aggregate G x (G.left e) (G.right e)=(polarity G x e:ℝ) := by
  classical
  have link (f : E) : joins G (G.left e) (G.right e) f ↔ f=e :=
    ⟨simple.unique e f,fun eq => by subst f; exact Or.inl ⟨rfl,rfl⟩⟩
  simp [aggregate,link]

theorem broken_midpoint [Fintype E] [DecidableEq V] (G : Network V E) (simple : Simple G) (x : V→Bool)
    (e : E) (broken : cost G x e≠0) :
    variation G x (mid (G.left e) (G.right e))=
      (variation G x (impulse (G.left e))+variation G x (impulse (G.right e)))/2+1 := by
  have h := midpoint_gap G x _ _ (simple.distinct e)
  rw [simple_aggregate G simple] at h
  simp [polarity,broken] at h
  linarith

theorem satisfied_convex [Fintype E] (G : Network V E) (x : V→Bool) (sat : ∀ e,cost G x e=0) :
    ConvexOn ℝ (unitBox V) (variation G x) := by
  refine ⟨convex_Icc ..,?_⟩
  intro u _ v _ a b ha hb _
  simp only [variation,polarity,sat,if_true,Int.cast_one,one_mul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  rw [show a*u (G.left e)+b*v (G.left e)-(a*u (G.right e)+b*v (G.right e))=
      a*(u (G.left e)-u (G.right e))+b*(v (G.left e)-v (G.right e)) by ring]
  simpa only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using
    abs_add_le (a*(u (G.left e)-u (G.right e))) (b*(v (G.left e)-v (G.right e)))

theorem simple_convex_iff [Fintype E] [DecidableEq V] (G : Network V E) (simple : Simple G) (x : V→Bool) :
    ConvexOn ℝ (unitBox V) (variation G x) ↔ ∀ e,cost G x e=0 := by
  refine ⟨fun convex e => ?_,satisfied_convex G x⟩
  have h := convex_pair G x convex (simple.distinct e)
  rw [simple_aggregate G simple] at h
  by_contra broken
  norm_num [polarity,broken] at h

end PhysicalPnp.SignedCutConvex
