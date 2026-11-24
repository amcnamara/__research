import PhysicalPnp.QuantumSearchRegister
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Data.Matrix.Basis

/-! Local complex operators on a tensor product with a finite on-site
alphabet. Its computational basis consists of functions from sites to
symbols. Locality is proved directly on these basis amplitudes. -/
namespace PhysicalPnp.QuantumSiteAlgebra

noncomputable section

abbrev H (I Q : Type*) := EuclideanSpace ℂ (I → Q)
abbrev Op (I Q : Type*) := Module.End ℂ (H I Q)

variable {I Q : Type*} [DecidableEq I] [Fintype Q]

def site (i : I) (M : Matrix Q Q ℂ) : Op I Q where
  toFun ψ := QuantumSearchHybrid.pack (fun x => ∑ q, M (x i) q * ψ (Function.update x i q))
  map_add' ψ φ := by
    ext1 x
    change (∑ q, M (x i) q * (ψ (Function.update x i q) + φ (Function.update x i q))) = _
    simp_rw [mul_add]
    exact Finset.sum_add_distrib
  map_smul' c ψ := by
    ext1 x
    change (∑ q, M (x i) q * (c * ψ (Function.update x i q))) =
      c * ∑ q, M (x i) q * ψ (Function.update x i q)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun q _ => by ring)

theorem site_apply (i : I) (M : Matrix Q Q ℂ) (ψ : H I Q) (x : I → Q) :
    site i M ψ x = ∑ q, M (x i) q * ψ (Function.update x i q) := rfl

theorem site_commute {i j : I} (ne : i ≠ j) (M N : Matrix Q Q ℂ) :
    Commute (site i M) (site j N) := by
  apply LinearMap.ext
  intro ψ
  ext1 x
  simp only [Module.End.mul_apply, site_apply, Function.update_of_ne ne, Function.update_of_ne ne.symm,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => by
    rw [Function.update_comm (β:=fun _ : I => Q) ne a b x]; ring))

def algebra (Q : Type*) [Fintype Q] (s : Finset I) : Subalgebra ℂ (Op I Q) :=
  Algebra.adjoin ℂ {T | ∃ i ∈ s, ∃ M : Matrix Q Q ℂ, T = site i M}

theorem site_mem (s : Finset I) {i : I} (hi : i ∈ s) (M : Matrix Q Q ℂ) :
    site i M ∈ algebra Q s := Algebra.subset_adjoin ⟨i,hi,M,rfl⟩

theorem mono (Q : Type*) [Fintype Q] : Monotone (algebra (I:=I) Q) := by
  intro s t sub
  apply Algebra.adjoin_mono
  rintro T ⟨i,hi,M,rfl⟩
  exact ⟨i,sub hi,M,rfl⟩

theorem disjoint (Q : Type*) [Fintype Q] {s t : Finset I} {x y : Op I Q}
    (apart : Disjoint s t) (hx : x ∈ algebra Q s) (hy : y ∈ algebra Q t) : Commute x y := by
  apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy
  rintro _ ⟨j,hj,N,rfl⟩
  apply Commute.symm
  apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute hx
  rintro _ ⟨i,hi,M,rfl⟩
  have ne : i ≠ j := fun eq => Finset.disjoint_left.mp apart hi (eq ▸ hj)
  exact (site_commute ne M N).symm

variable [DecidableEq Q]

def matrixUnit (i : I) (a b : Q) : Op I Q := site i (Matrix.stdBasisMatrix a b 1)

theorem matrixUnit_apply (i : I) (a b : Q) (ψ : H I Q) (x : I → Q) :
    matrixUnit i a b ψ x = if x i = a then ψ (Function.update x i b) else 0 := by
  rw [matrixUnit, site_apply]
  by_cases eq : x i = a
  · rw [if_pos eq, Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
    · simp [Matrix.stdBasisMatrix, eq]
    · intro q _ nq
      simp [Matrix.stdBasisMatrix, eq, Ne.symm nq]
  · simp [Matrix.stdBasisMatrix, eq, Ne.symm eq]

/-- The four basis indices specify an arbitrary complex two-site operator. -/
def twoSite (i j : I) (M : Matrix (Q × Q) (Q × Q) ℂ) : Op I Q :=
  ∑ p : Q × Q, ∑ q : Q × Q, M p q • (matrixUnit i p.1 q.1 * matrixUnit j p.2 q.2)

theorem twoSite_mem (s : Finset I) {i j : I} (hi : i ∈ s) (hj : j ∈ s)
    (M : Matrix (Q × Q) (Q × Q) ℂ) : twoSite i j M ∈ algebra Q s :=
  (algebra Q s).sum_mem (fun p _ => (algebra Q s).sum_mem (fun q _ =>
    (algebra Q s).smul_mem ((algebra Q s).mul_mem (site_mem s hi _) (site_mem s hj _)) (M p q)))

private theorem pair_apply {i j : I} (ne : i ≠ j) (p q : Q × Q) (ψ : H I Q) (x : I → Q) :
    (matrixUnit i p.1 q.1 * matrixUnit j p.2 q.2) ψ x =
      if (x i,x j) = p then ψ (Function.update (Function.update x i q.1) j q.2) else 0 := by
  rcases p with ⟨a,b⟩
  rw [Module.End.mul_apply, matrixUnit_apply]
  by_cases ha : x i = a <;> by_cases hb : x j = b <;>
    simp [matrixUnit_apply, Function.update_of_ne ne.symm, ha, hb]

variable [Fintype I]

omit [DecidableEq Q] in
private theorem op_sum {J : Type*} [Fintype J] (f : J → Op I Q) (ψ : H I Q) (x : I → Q) :
    (∑ r, f r) ψ x = ∑ r, f r ψ x := by
  rw [LinearMap.sum_apply, QuantumSearchRegister.at_sum]

theorem twoSite_apply {i j : I} (ne : i ≠ j) (M : Matrix (Q × Q) (Q × Q) ℂ) (ψ : H I Q) (x : I → Q) :
    twoSite i j M ψ x =
      ∑ q : Q × Q, M (x i,x j) q * ψ (Function.update (Function.update x i q.1) j q.2) := by
  simp only [twoSite, op_sum, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, pair_apply ne]
  rw [Finset.sum_eq_single_of_mem (x i,x j) (Finset.mem_univ _)]
  · simp
  · intro p _ np
    simp [Ne.symm np]

end
end PhysicalPnp.QuantumSiteAlgebra
