import PhysicalPnp.WiringProjectiveTheta
import PhysicalPnp.WiringProjectiveMoments
import Mathlib.Data.Real.StarOrdered

/-! The real Gram certificate obtained from the sixteen entries of each rational
four-dimensional projector. Exact row sums make the theta-body upper bound sharp. -/

namespace PhysicalPnp.WiringProjective.Theta

open SharingCircle (Order)
open WiringSoftGround
open WiringNinePhase (Affine)
open Moments
open scoped Matrix

private theorem row_zeros {e p : Order n} (W : Witness e p) (i : Fin n) :
    W.M (some i) (some (e i))=0 ∧ W.M (some i) (some (p i))=0 ∧
    W.M (some (e i)) (some (p i))=0 := by
  have h := W.row i (some i)
  rw [W.diagonal, W.symm (some i) none] at h
  have h' := W.row i (some (e i))
  rw [W.diagonal, W.symm (some (e i)) none, W.symm (some (e i)) (some i)] at h'
  have a := (W.pairs i (e i)).1
  have b := (W.pairs i (p i)).1
  exact ⟨by linarith,by linarith,by linarith⟩

theorem edge_zero {e p : Order n} (W : Witness e p) {u v : Fin n} (h : (graph e p).Adj u v) :
    W.M (some u) (some v)=0 := by
  obtain ⟨_,t,ports⟩ := h
  have zero : W.M (some (Packing.endpoints e p t).1) (some (Packing.endpoints e p t).2)=0 := by
    obtain ⟨i,k⟩ := t
    fin_cases k
    · exact (row_zeros W i).1
    · exact (row_zeros W i).2.1
    · exact (row_zeros W i).2.2
  rcases ports with pair|pair
  · simpa only [pair] using zero
  · exact (W.symm _ _).trans (by simpa only [pair] using zero)

/-- Each column lists the sixteen real matrix entries divided by two. The handle
is the identity projector, so its Euclidean norm is one. -/
noncomputable def coordinates (P : Fin n → Mat) :
    Matrix (Fin 4 × Fin 4) (Option (Fin n)) ℝ :=
  fun ij s => (Moments.data P s ij.2 ij.1 : ℝ)/2

noncomputable def gram (P : Fin n → Mat) :=
  (coordinates P)ᴴ * coordinates P

theorem gram_entry (P : Fin n → Mat) (i j : Option (Fin n)) :
    gram P i j = (dot (Moments.data P i) (Moments.data P j) : ℝ) := by
  simp only [gram,Matrix.mul_apply,Matrix.conjTranspose_apply,star_trivial,coordinates,
    Fintype.sum_prod_type,entry_sum]
  push_cast
  simp_rw [div_mul_div_comm,show (2:ℝ)*2=4 by norm_num]
  simp only [Finset.sum_div]

noncomputable def projectorTable (e p : Order n) (P : Fin n → Mat)
    (proj : ∀ i, IsProjection (P i)) (rows : Affine Mat e p P) : Table (graph e p) where
  M := gram P
  positive := Matrix.posSemidef_conjTranspose_mul_self _
  unit := by
    rw [gram_entry]
    exact_mod_cast (of_projectors e p P proj rows).norm
  diagonal i := by
    simp only [gram_entry]
    exact_mod_cast (of_projectors e p P proj rows).diagonal i
  exclusive h := by
    rw [gram_entry]
    exact_mod_cast edge_zero (of_projectors e p P proj rows) h

theorem projector_entry (e p : Order n) (P : Fin n → Mat) (proj : ∀ i, IsProjection (P i))
    (rows : Affine Mat e p P) (i j : Option (Fin n)) :
    (projectorTable e p P proj rows).M i j = ((of_projectors e p P proj rows).M i j : ℝ) :=
  gram_entry P i j

theorem projector_mass (e p : Order n) (P : Fin n → Mat) (proj : ∀ i, IsProjection (P i))
    (rows : Affine Mat e p P) : 3 * mass (projectorTable e p P proj rows) = (n : ℝ) := by
  let W := of_projectors e p P proj rows
  have row (i : Fin n) : W.M none (some i)+W.M none (some (e i))+W.M none (some (p i))=1 :=
    (W.row i none).trans W.norm
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => row i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_one] at eq
  rw [Equiv.sum_comp e (fun i => W.M none (some i)), Equiv.sum_comp p (fun i => W.M none (some i))] at eq
  have value : (3:ℚ)*(∑ i,W.M none (some i))=n := by linarith
  unfold mass
  simp_rw [projector_entry]
  exact_mod_cast value

/-- A concrete feasible table attains the universal upper bound. -/
theorem projector_max (e p : Order n) (proper : Packing.Proper e p) (P : Fin n → Mat)
    (proj : ∀ i, IsProjection (P i)) (rows : Affine Mat e p P) :
    IsGreatest (Set.range (mass (G := graph e p))) ((n : ℝ)/3) := by
  constructor
  · refine ⟨projectorTable e p P proj rows,?_⟩
    linarith only [projector_mass e p P proj rows]
  · rintro _ ⟨T,rfl⟩
    linarith only [mass_bound e p proper T]

theorem theta_of_projectors (e p : Order n) (proper : Packing.Proper e p) (P : Fin n → Mat)
    (proj : ∀ i, IsProjection (P i)) (rows : Affine Mat e p P) :
    theta (graph e p) = (n : ℝ)/3 :=
  (projector_max e p proper P proj rows).csSup_eq

end PhysicalPnp.WiringProjective.Theta
