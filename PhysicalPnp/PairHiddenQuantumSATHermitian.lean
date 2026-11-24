import PhysicalPnp.PairHiddenQuantumSAT
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! The constructed operator is Hermitian in the actual computational basis.
Every clause term is an orthogonal projector, including constant, empty and
repeated-literal clauses. -/
namespace PhysicalPnp.PairHiddenQuantumSAT
open Std.Sat (CNF)

noncomputable def ket (y : Config b) : State b := fun x=>if x=y then 1 else 0

noncomputable def entries (T : Op b) : Matrix (Config b) (Config b) ℂ := fun x y=>T (ket y) x

private theorem coefficient_ket (m y : Config b) : coefficient m (ket y)=graph m y := by
  change (∑x,(if x=y then (1:ℂ) else 0)*graph m x)=_
  simp [ite_mul]

/-- The computational matrix entries obtained from the proved resolution
of the identity, without constructing an exponentially large matrix. -/
theorem matrix_formula (T : Op b) (e : Config b→ℂ) (diag : ∀m,T (graph m)=e m • graph m) (x y : Config b) :
    entries T x y=(∑m,e m*graph m x*graph m y)/(32:ℂ)^b := by
  apply (eq_div_iff (pow_ne_zero b (by norm_num : (32:ℂ)≠0))).mpr
  have applied := congrFun (congrArg T (expansion (ket y))) x
  simp only [map_sum,map_smul,diag,coefficient_ket,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at applied
  calc
    entries T x y * (32:ℂ)^b = (32:ℂ)^b * T (ket y) x := mul_comm ..
    _ = _ := applied.symm.trans (Finset.sum_congr rfl (fun m _=>by ring))

theorem hermitian_of_real (T : Op b) (e : Config b→ℝ) (diag : ∀m,T (graph m)=(e m : ℂ) • graph m) :
    (entries T).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro x y
  rw [matrix_formula T _ diag y x,matrix_formula T _ diag x y]
  simp [Complex.star_def,graph,mul_left_comm,mul_comm,mul_assoc]

theorem row_hermitian (c : CNF.Clause (Site b)) : (entries (row c)).IsHermitian := by
  apply hermitian_of_real _ (fun m=>if c.eval (value m) then 0 else 1)
  intro m
  rw [row_eigen]
  cases c.eval (value m) <;> simp

theorem hamiltonian_hermitian (F : CNF (Site b)) : (entries (hamiltonian F)).IsHermitian := by
  apply hermitian_of_real _ (fun m=>(HotReadout.violations F (value m):ℝ))
  intro m
  simpa only [Complex.ofReal_natCast] using hamiltonian_eigen F m

end PhysicalPnp.PairHiddenQuantumSAT
