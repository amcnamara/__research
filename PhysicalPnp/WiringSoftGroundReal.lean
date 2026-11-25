import PhysicalPnp.WiringSoftGround
import Mathlib.Data.Real.Basic

/-! The unrestricted real minimum of the unit-penalty wire energy. Summing the
residuals over the stations counts each wire value three times. This cancels
the linear terms around the constant value 3/10 for all choices of wiring. -/
namespace PhysicalPnp.WiringSoftGround.RealModel
open SharingCircle (Order)

private theorem shifted (x : Fin n→ℝ) (a : ℝ) :
    (∑i,(x i+a)^2)=(∑i,(x i)^2)+(2*a)*(∑i,x i)+(n:ℝ)*a^2 := by
  calc (∑i,(x i+a)^2) = ∑i,((x i)^2+(2*a)*x i+a^2) :=
         Finset.sum_congr rfl (fun _ _=>by ring)
       _ = _ := by simp [Finset.sum_add_distrib,←Finset.mul_sum]

theorem completion (e p : Order n) (x : Fin n→ℝ) :
    energy e p x=(n:ℝ)/10+(∑i,(x i-3/10)^2)+∑i,(row e p x i+1/10)^2 := by
  simp only [sub_eq_add_neg,shifted]
  rw [row_sum]
  unfold energy penalty WiringIntegerGround.energy
  ring

theorem uniform (e p : Order n) : energy e p (fun _=>(3/10:ℝ))=(n:ℝ)/10 := by
  have zero (i : Fin n) : row e p (fun _=>(3/10:ℝ)) i+1/10=0 := by norm_num [row]
  rw [completion]
  simp only [sub_self,zero,zero_pow (by decide : (2:ℕ)≠0),Finset.sum_const_zero,add_zero]

/-- Equality at the minimum pins every coordinate, including the vacuous
case of a board with no stations. -/
theorem minimum (e p : Order n) (x : Fin n→ℝ) :
    (n:ℝ)/10≤energy e p x ∧ (energy e p x=(n:ℝ)/10 ↔ x=fun _=>3/10) := by
  have id := completion e p x
  have a := Finset.sum_nonneg (s:=Finset.univ) (fun i _=>sq_nonneg (x i-3/10))
  have b := Finset.sum_nonneg (s:=Finset.univ) (fun i _=>sq_nonneg (row e p x i+1/10))
  refine ⟨by linarith,?_,?_⟩
  · intro h
    have z : (∑i,(x i-3/10)^2)=0 := by linarith
    funext i
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _=>sq_nonneg (x j-3/10))).mp z i (Finset.mem_univ i)))
  · rintro rfl
    exact uniform e p

theorem minimizes_iff (e p : Order n) (x : Fin n→ℝ) :
    (∀y : Fin n→ℝ,energy e p x≤energy e p y) ↔ x=fun _=>3/10 := by
  constructor
  · intro h
    apply (minimum e p x).2.mp
    exact le_antisymm ((h _).trans_eq (uniform e p)) (minimum e p x).1
  · rintro rfl y
    rw [uniform]
    exact (minimum e p y).1

end PhysicalPnp.WiringSoftGround.RealModel
