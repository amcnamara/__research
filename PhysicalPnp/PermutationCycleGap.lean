import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! The quadratic form of the unweighted permutation-cycle Laplacian on
complex amplitudes. Summing differences along a simple orbit path and
applying Cauchy–Schwarz gives an inverse-square bound on every normalized
mean-zero excitation of a single cycle. -/
namespace PhysicalPnp.PermutationCycleGap

variable {V : Type*} [Fintype V]

noncomputable def normSq (f : V→ℂ) : ℝ := ∑x, ‖f x‖^2
noncomputable def energy (p : Equiv.Perm V) (f : V→ℂ) : ℝ := ∑x, ‖f (p x)-f x‖^2

theorem energy_nonneg (p : Equiv.Perm V) (f : V→ℂ) : 0≤energy p f := Finset.sum_nonneg (fun _ _=>sq_nonneg _)

theorem normSq_nonneg (f : V→ℂ) : 0≤normSq f := Finset.sum_nonneg (fun _ _=>sq_nonneg _)

private theorem sum_square {I : Type*} (s : Finset I) (g : I→ℂ) :
    ‖∑i∈s,g i‖^2 ≤ (s.card:ℝ)*(∑i∈s,‖g i‖^2) := by
  calc
    _ ≤ (∑i∈s,‖g i‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s g) 2
    _ ≤ _ := sq_sum_le_card_mul_sum_sq

/-- Any pair of labels has a forward path of length below N, visiting no
edge twice. The estimate uses the full energy once. -/
theorem pair_bound (p : Equiv.Perm V) (connected : p.IsCycleOn Set.univ) (f : V→ℂ) (x y : V) :
    ‖f y-f x‖^2 ≤ (Fintype.card V : ℝ)*energy p f := by
  classical
  let visit := fun k : ℕ => (p^k) x
  let edge := fun u : V => f (p u)-f u
  have cycle : p.IsCycleOn (↑(Finset.univ : Finset V)) := by simpa using connected
  obtain ⟨k,hk,ends⟩ := cycle.exists_pow_eq (Finset.mem_univ x) (Finset.mem_univ y)
  have short : k<Fintype.card V := by simpa using hk
  have inject : ∀ i∈Finset.range k, ∀ j∈Finset.range k,visit i=visit j→i=j := by
    intro i hi j hj eq
    have mod_ := (cycle.pow_apply_eq_pow_apply (Finset.mem_univ x)).1 eq
    exact mod_.eq_of_lt_of_lt ((Finset.mem_range.mp hi).trans hk) ((Finset.mem_range.mp hj).trans hk)
  have telescope : (∑i∈Finset.range k,edge (visit i))=f y-f x := by
    simpa [edge,visit,pow_succ',Equiv.Perm.mul_apply,ends] using
      (Finset.sum_range_sub (fun i=>f ((p^i) x)) k)
  have partialBound : (∑i∈Finset.range k,‖edge (visit i)‖^2) ≤ energy p f := by
    rw [← Finset.sum_image (f:=fun u=>‖edge u‖^2) inject]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>sq_nonneg _)
  rw [←telescope]
  calc
    _ ≤ (k:ℝ)*(∑i∈Finset.range k,‖edge (visit i)‖^2) := by
      simpa only [Finset.card_range] using sum_square (Finset.range k) (fun i=>edge (visit i))
    _ ≤ _ := mul_le_mul (by exact_mod_cast short.le) partialBound
      (Finset.sum_nonneg (fun _ _=>sq_nonneg _)) (by positivity)

/-- All normalized energies in the mean-zero sector of one permutation
cycle lie at least 1/N² above zero. This formulation also covers the empty
label type without dividing by its size. -/
theorem poincare (p : Equiv.Perm V) (connected : p.IsCycleOn Set.univ) (f : V→ℂ) (zero : ∑x,f x=0) :
    normSq f ≤ (Fintype.card V : ℝ)^2*energy p f := by
  classical
  rcases isEmpty_or_nonempty V with empty|nonempty
  · haveI := empty
    simp [normSq,energy]
  · let N : ℝ := Fintype.card V
    have positive : 0<N := by dsimp [N]; exact_mod_cast (Fintype.card_pos_iff.mpr nonempty)
    have localBound (i : V) : ‖f i‖^2 ≤ N*energy p f := by
      have sum_ : (∑j : V,(f i-f j))=(Fintype.card V : ℂ)*f i := by
        simp [Finset.sum_sub_distrib,zero,nsmul_eq_mul]
      have avg : N^2*‖f i‖^2 ≤ N*(∑j : V,‖f i-f j‖^2) := by
        have c := sum_square (Finset.univ : Finset V) (fun j=>f i-f j)
        rw [sum_,norm_mul,Complex.norm_natCast,mul_pow] at c
        simpa [N] using c
      have differences : (∑j : V,‖f i-f j‖^2) ≤ N*(N*energy p f) := by
        calc
          _ ≤ ∑ _ : V,N*energy p f := Finset.sum_le_sum (fun j _=>pair_bound p connected f j i)
          _ = _ := by simp [N,nsmul_eq_mul]
      apply le_of_mul_le_mul_left (a:=N^2) _ (sq_pos_of_pos positive)
      calc N^2*‖f i‖^2 ≤ N*(N*(N*energy p f)) := avg.trans (mul_le_mul_of_nonneg_left differences positive.le)
           _ = _ := by ring
    calc
      _ ≤ ∑ _ : V,N*energy p f := Finset.sum_le_sum (fun i _=>localBound i)
      _ = _ := by simp [N,nsmul_eq_mul,pow_two,mul_assoc]

theorem excitation (p : Equiv.Perm V) (connected : p.IsCycleOn Set.univ) (f : V→ℂ)
    (zero : ∑x,f x=0) (normalized : normSq f=1) (size : 0<Fintype.card V) :
    1/(Fintype.card V : ℝ)^2 ≤ energy p f := by
  have bound:=poincare p connected f zero
  rw [normalized,mul_comm] at bound
  exact (div_le_iff₀ (by positivity)).mpr bound

end PhysicalPnp.PermutationCycleGap
