import PhysicalPnp.SignedCutField
import Mathlib.Data.Real.Basic

/-! Binary observations of a qubit with a classical flag. The two real
coordinates are the Z and X components of a Bloch vector. Each flag has
its own allowed affine effect on the real great circle. -/

namespace PhysicalPnp.FlaggedQubit

abbrev Plane := ℝ × ℝ
def dot (u v : Plane) := u.1*v.1+u.2*v.2
def UnitAxis (v : Plane) := v.1^2+v.2^2=1

structure Effect where
  bias : Bool→ℝ
  axis : Bool→Plane
  allowed : ∀ (f : Bool) (q : Plane),UnitAxis q →
    0≤bias f+dot (axis f) q ∧ bias f+dot (axis f) q≤1

def hubValue (e : Effect) (f : Bool) := e.bias f
noncomputable def rimValue (e : Effect) (q : Plane) :=
  (e.bias false+dot (e.axis false) q+e.bias true-dot (e.axis true) q)/2

theorem negate_unit {q : Plane} (h : UnitAxis q) : UnitAxis (-q) := by
  simpa [UnitAxis] using h

theorem dot_neg (a q : Plane) : dot a (-q)= -dot a q := by simp [dot]; ring

theorem dot_bound {a q : Plane} (ha : UnitAxis a) (hq : UnitAxis q) : |dot a q|≤1 := by
  have eq : (dot a q)^2+(a.1*q.2-a.2*q.1)^2=1 := by
    calc (dot a q)^2+(a.1*q.2-a.2*q.1)^2=(a.1^2+a.2^2)*(q.1^2+q.2^2) := by unfold dot; ring
         _ = 1 := by rw [ha,hq,one_mul]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (a.1*q.2-a.2*q.1)],by nlinarith [sq_nonneg (a.1*q.2-a.2*q.1)]⟩

theorem opposite (e : Effect) (f : Bool) (q : Plane) (h : UnitAxis q) :
    0≤e.bias f-dot (e.axis f) q ∧ e.bias f-dot (e.axis f) q≤1 := by
  simpa only [dot_neg,sub_eq_add_neg] using e.allowed f (-q) (negate_unit h)

theorem hub_band (e : Effect) (f : Bool) : 0≤hubValue e f ∧ hubValue e f≤1 := by
  let q : Plane := (1,0)
  have unit : UnitAxis q := by norm_num [UnitAxis,q]
  obtain ⟨a,b⟩ := e.allowed f q unit
  obtain ⟨c,d⟩ := opposite e f q unit
  unfold hubValue
  constructor <;> linarith

theorem rim_band (e : Effect) (q : Plane) (h : UnitAxis q) : 0≤rimValue e q ∧ rimValue e q≤1 := by
  obtain ⟨a,b⟩ := e.allowed false q h
  obtain ⟨c,d⟩ := opposite e true q h
  unfold rimValue
  constructor <;> linarith

theorem axis_bound (e : Effect) (f : Bool) (q : Plane) (h : UnitAxis q) : |dot (e.axis f) q|≤1/2 := by
  obtain ⟨a,b⟩ := e.allowed f q h
  obtain ⟨c,d⟩ := opposite e f q h
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem hub_rim_bound (e : Effect) (f : Bool) (q : Plane) (h : UnitAxis q) :
    |hubValue e f-rimValue e q|≤1/2 := by
  have p := e.allowed false q h
  have s := e.allowed true q h
  have m := opposite e false q h
  have t := opposite e true q h
  cases f <;> unfold hubValue rimValue <;> apply abs_le.mpr <;> constructor <;> linarith

theorem rim_pair_bound (e : Effect) (q r u : Plane) (d : ℝ) (hd : 0≤d) (unit : UnitAxis u)
    (hz : q.1-r.1=d*u.1) (hx : q.2-r.2=d*u.2) :
    |rimValue e q-rimValue e r|≤d/2 := by
  have delta : rimValue e q-rimValue e r=d/2*(dot (e.axis false) u-dot (e.axis true) u) := by
    unfold rimValue dot
    linear_combination ((e.axis false).1-(e.axis true).1)/2*hz + ((e.axis false).2-(e.axis true).2)/2*hx
  rw [delta,abs_mul,abs_of_nonneg (by positivity : 0≤d/2)]
  obtain ⟨a,b⟩ := abs_le.mp (axis_bound e false u unit)
  obtain ⟨c,v⟩ := abs_le.mp (axis_bound e true u unit)
  exact mul_le_of_le_one_right (by positivity) (abs_le.mpr ⟨by linarith,by linarith⟩)

def flagTest : Effect where
  bias f := if f then 0 else 1
  axis _ := (0,0)
  allowed f _ _ := by cases f <;> simp [dot]

noncomputable def polarTest (u : Plane) (unit : UnitAxis u) : Effect where
  bias _ := 1/2
  axis f := if f then (-u.1/2,-u.2/2) else (u.1/2,u.2/2)
  allowed f q h := by
    obtain ⟨lo,hi⟩ := abs_le.mp (dot_bound unit h)
    cases f <;> simp [dot] at lo hi ⊢ <;> constructor <;> linarith

theorem rim_pair_hit (q r u : Plane) (d : ℝ) (unit : UnitAxis u)
    (hz : q.1-r.1=d*u.1) (hx : q.2-r.2=d*u.2) :
    rimValue (polarTest u unit) q-rimValue (polarTest u unit) r=d/2 := by
  simp [rimValue,polarTest,dot]
  unfold UnitAxis at unit
  linear_combination u.1/2 * hz + u.2/2 * hx + d/2 * unit

end PhysicalPnp.FlaggedQubit
