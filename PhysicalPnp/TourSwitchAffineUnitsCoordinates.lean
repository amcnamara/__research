import PhysicalPnp.TourSwitchAffineUnits
import PhysicalPnp.TourSwitchExceptionalGraph
import Mathlib.Algebra.Group.Units.Equiv

/-! A different affine numbering may be chosen on each side of a layer.
It preserves the common-multiplier property and the optional single-switch
condition. A generating difference forces one choice on all lane sources
in any injective matching of the raw two-edge union. -/
namespace PhysicalPnp.TourSwitchAffineUnits

open TourSwitchTranslation (Lane)
open TourSwitchExceptionalGraph (LinkedPair)

structure Coordinates (s : ℕ) where
  factor : (Lane s)ˣ
  offset : Lane s

def Coordinates.perm (d : Coordinates s) : Equiv.Perm (Lane s) :=
  d.factor.mulLeft.trans (Equiv.addRight d.offset)

@[simp] theorem Coordinates.at_site (d : Coordinates s) (x : Lane s) :
    d.perm x=(d.factor : Lane s)*x+d.offset := rfl

/-- Coordinates are allowed to change independently at the two layers.
Both options are transformed with the same new multiplier. -/
def reindex (src dst : Coordinates s) (c : Layer s) : Layer s :=
  let a := (dst.factor : Lane s)*c.scale*(src.factor⁻¹ : (Lane s)ˣ)
  let shift := fun v => (dst.factor : Lane s)*v+dst.offset-a*src.offset
  ⟨a,shift c.first,shift c.second⟩

theorem reindex_apply (src dst : Coordinates s) (c : Layer s) (f : Bool) (x : Lane s) :
    ((reindex src dst c).motion f).apply (src.perm x) = dst.perm ((c.motion f).apply x) := by
  have cancel : (↑src.factor⁻¹ : Lane s)*src.factor=1 := Units.inv_mul src.factor
  cases f <;> simp only [Layer.motion,Layer.pick,reindex,Motion.apply,Coordinates.at_site,Bool.false_eq_true,↓reduceIte] <;>
    ring_nf at * <;> linear_combination (dst.factor:Lane s)*c.scale*x*cancel

def Linked (c : Layer s) : Prop := c.first=c.second ∨ IsUnit (c.second-c.first)

theorem reindex_difference (src dst : Coordinates s) (c : Layer s) :
    (reindex src dst c).second-(reindex src dst c).first=(dst.factor : Lane s)*(c.second-c.first) := by
  simp [reindex]; ring

theorem reindex_admissible (src dst : Coordinates s) (c : Layer s) :
    IsUnit (reindex src dst c).scale ↔ IsUnit c.scale := by simp [reindex]

theorem reindex_linked (src dst : Coordinates s) (c : Layer s) : Linked (reindex src dst c) ↔ Linked c := by
  have zero (c : Layer s) : Linked c ↔ c.second-c.first=0 ∨ IsUnit (c.second-c.first) := by
    exact or_congr (eq_comm.trans sub_eq_zero.symm) Iff.rfl
  rw [zero,zero,reindex_difference]
  simp

noncomputable def alternatives (c : Layer s) (unit : IsUnit c.scale) : Bool→Equiv.Perm (Lane s) :=
  fun f=>(c.motion f).perm unit

theorem alternatives_apply (c : Layer s) (unit : IsUnit c.scale) (f : Bool) (x : Lane s) :
    alternatives c unit f x = (c.motion f).apply x := rfl

theorem linked_pair (c : Layer s) (unit : IsUnit c.scale) (lk : Linked c) :
    LinkedPair (alternatives c unit) := by
  rcases lk with eq|gen
  · left
    apply Equiv.ext
    intro x
    change c.scale*x+c.first=c.scale*x+c.second
    rw [eq]
  · right
    let inv : Lane s := ↑unit.unit⁻¹
    let delta := inv*(c.second-c.first)
    have cancel : c.scale*inv=1 := by
      change c.scale*(↑unit.unit⁻¹ : Lane s)=1
      exact Units.mul_inv_of_eq unit.unit_spec
    have shifted : c.scale*delta = c.second-c.first := by
      change c.scale*(inv*(c.second-c.first))=_
      rw [←mul_assoc,cancel,one_mul]
    have twist : (alternatives c unit false)⁻¹ * alternatives c unit true =
        (TourSwitchTranslation.Motion.mk false delta).perm := by
      apply Equiv.ext
      intro x
      apply (alternatives c unit false).injective
      rw [Equiv.Perm.mul_apply,Equiv.Perm.apply_inv_self]
      change c.scale*x+c.second=c.scale*(x+delta)+c.first
      rw [mul_add,shifted]; abel
    rw [twist,TourSwitchTranslation.rotation_iff,TourSwitchTranslation.inverse_iff]
    exact (Units.isUnit unit.unit⁻¹).mul gen

theorem reindex_perm (src dst : Coordinates s) (c : Layer s) (unit : IsUnit c.scale) (f : Bool) :
    src.perm.trans (alternatives (reindex src dst c) ((reindex_admissible src dst c).2 unit) f) =
      (alternatives c unit f).trans dst.perm := Equiv.ext (reindex_apply src dst c f)

end PhysicalPnp.TourSwitchAffineUnits
