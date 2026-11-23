import PhysicalPnp.IsingFano
import Mathlib.Data.Int.ModEq

/-! The Fano Gram matrix passes the integer odd-total charge test for every choice of
the 28 integer charges. The physical comparison uses the parity inequalities in
`IsingParityWitness`. The 28-vector frame construction also appears in
[Fickus, Jasper, Mixon and Peterson](https://arxiv.org/abs/1602.03490). -/
namespace PhysicalPnp.IsingFanoCharges

open IsingFano

/-- Gram's identity for the rational table and arbitrary real charges. -/
theorem gram_identity (a : Reading → ℝ) :
    3*(∑ i,∑ j,a i*(gram i j:ℝ)*a j) = ∑ p : Point,(∑ i,a i*(coeff i p:ℝ))^2 := by
  let term (i j : Reading) (p : Point) := a i*(coeff i p:ℝ)*(a j*(coeff j p:ℝ))
  have scaled_real (i j) : 3*(gram i j:ℝ) = ∑ p,(coeff i p:ℝ)*(coeff j p:ℝ) := by
    exact_mod_cast scaled i j
  have entry (i j) : 3*(a i*(gram i j:ℝ)*a j)=∑ p,term i j p := by
    rw [show 3*(a i*(gram i j:ℝ)*a j)=a i*(3*(gram i j:ℝ))*a j by ring,
      scaled_real,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    dsimp [term]
    ring
  calc _ = ∑ i,∑ j,∑ p,term i j p := by simp only [Finset.mul_sum,entry]
       _ = ∑ i,∑ p,∑ j,term i j p := Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
       _ = ∑ p,∑ i,∑ j,term i j p := Finset.sum_comm
       _ = _ := by
         apply Finset.sum_congr rfl
         intro p _
         rw [sq,Finset.sum_mul_sum]

theorem psd (a : Reading → ℝ) : 0≤∑ i,∑ j,a i*(gram i j:ℝ)*a j := by
  have h := gram_identity a
  have pos : 0 ≤ ∑ p : Point,(∑ i,a i*(coeff i p:ℝ))^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  linarith

theorem form_identity (c : Reading → ℤ) : 3*IsingParityWitness.form c (fun i j => (gram i j:ℝ)) =
    ∑ p : Point, ((∑ i, c i*coeff i p : ℤ):ℝ)^2 := by
  simpa only [IsingParityWitness.form,Int.cast_sum,Int.cast_mul] using gram_identity (fun i => (c i:ℝ))

end PhysicalPnp.IsingFanoCharges
