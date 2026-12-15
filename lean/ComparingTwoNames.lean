import Mathlib

/-! Realify the joint Hilbert space. This checks the two positivity arguments
and the loss in the score once the teleportation probabilities are given. -/

namespace ComparingTwoNames
open scoped RealInnerProductSpace
open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Normalize the two commuting means on the support of their product
to inverse weights, so the second weight is W and the matched form T.
The test (Wv,-v) on the positive block gives the hypothesis below. -/
theorem geometric [FiniteDimensional ℝ E] (T W : E →ₗ[ℝ] E)
    (ht : T.IsSymmetric) (hw : ∀ v, v ≠ 0 → 0 < ⟪W v, v⟫)
    (block : ∀ v, ⟪W v, T v⟫ ≤ ⟪W v, v⟫) (ψ : E) :
    ⟪ψ, T ψ⟫ ≤ ⟪ψ, ψ⟫ := by
  let n := finrank ℝ E
  have hn : finrank ℝ E = n := rfl
  let b := ht.eigenvectorBasis hn
  have bound (i : Fin n) : ht.eigenvalues hn i ≤ 1 := by
    have hi := block (b i)
    rw [ht.apply_eigenvectorBasis hn i, inner_smul_right, RCLike.ofReal_real_eq_id] at hi
    have hp : 0 < ⟪W (b i), b i⟫ := hw _ (b.toBasis.ne_zero i)
    change ht.eigenvalues hn i * ⟪W (b i), b i⟫ ≤ ⟪W (b i), b i⟫ at hi
    nlinarith only [hi,hp]
  rw [← b.sum_inner_mul_inner ψ (T ψ), ← b.sum_inner_mul_inner ψ ψ]
  refine Finset.sum_le_sum fun i _ => ?_
  have ev := ht.eigenvectorBasis_apply_self_apply hn ψ i
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
    RCLike.ofReal_real_eq_id] at ev
  change ⟪b i,T ψ⟫ = ht.eigenvalues hn i * ⟪b i, ψ⟫ at ev
  rw [ev, real_inner_comm ψ (b i)]
  nlinarith only [mul_le_mul_of_nonneg_right (bound i)
    (sq_nonneg ⟪ψ, b i⟫)]

/-- Squared leakage for any positive contraction. -/
theorem leakage (T : E →ₗ[ℝ] E) (symm : T.IsSymmetric)
    (pos : ∀ v, 0 ≤ ⟪v, T v⟫) (cap : ∀ v, ⟪v,T v⟫ ≤ ⟪v,v⟫) (ψ : E) :
    ‖T ψ‖^2 ≤ ⟪ψ,T ψ⟫ := by
  have h := pos (ψ - T ψ)
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, ← symm ψ (T ψ)] at h
  rw [← real_inner_self_eq_norm_sq]
  linarith only [h, cap (T ψ)]

/-- Use u=(X-L)ψ, v=(Z-c)ψ, w=(Z-L)ψ. The two cuts pay
squared norms. The other hypothesis is the block tested at (cψ,-Xψ). -/
theorem loss (ψ u v w : E) (c r : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hu : ‖u‖^2 ≤ r) (hw : ‖w‖^2 ≤ ⟪w,ψ⟫)
    (block : c^2 * r ≤ ‖v‖^2 + 2*c*⟪w,u + v + c • ψ - w⟫) :
    c^3 * r ≤ 4 * (‖v‖^2 + 2*c*⟪w,ψ⟫) := by
  have h1 := sq_nonneg ‖(2 : ℝ) • w - c • u‖
  have h2 := sq_nonneg ‖c • w - v‖
  rw [norm_sub_sq_real, real_inner_smul_left, inner_smul_right,
      norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs] at h1
  rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs] at h2
  simp only [inner_sub_right, inner_add_right, inner_smul_right,
    real_inner_self_eq_norm_sq] at block
  have pos : 0 ≤ ⟪w, ψ⟫ := (sq_nonneg _).trans hw
  have coeff : 0 ≤ 2 - 2*c + c^2 := by nlinarith
  have cap : 2 - 2*c + 3*c^2 ≤ 4 := by nlinarith
  have mid : c^2 * r ≤ 4 * ‖v‖^2 + 8 * ⟪w, ψ⟫ := by
    linarith only [h1, h2, block, mul_le_mul_of_nonneg_left hu (sq_nonneg c),
      mul_le_mul_of_nonneg_left hw coeff, mul_le_mul_of_nonneg_right cap pos]
  linarith only [mul_le_mul_of_nonneg_left mid hc,
    mul_le_mul_of_nonneg_right hc' (sq_nonneg ‖v‖)]

/-- For a unit vector ψ take c equal to the matched expectation. X is
either local mean. The same block after exchanging X and Y is allowed. -/
theorem residual (X Y L Z : E →ₗ[ℝ] E)
    (sx : X.IsSymmetric) (sl : L.IsSymmetric) (sz : Z.IsSymmetric)
    (comm : ∀ u, Y (X u) = Z (Z u)) (xz : ∀ u, X (Z u) = Z (X u))
    (pos : ∀ u, 0 ≤ ⟪u,L u⟫) (lx : ∀ u, ⟪u,L u⟫ ≤ ⟪u,X u⟫)
    (ly : ∀ u, ⟪u,L u⟫ ≤ ⟪u,Y u⟫) (lz : ∀ u, ⟪u,L u⟫ ≤ ⟪u,Z u⟫)
    (cx : ∀ u, ⟪u,X u⟫ ≤ ⟪u,u⟫) (cz : ∀ u, ⟪u,Z u⟫ ≤ ⟪u,u⟫)
    (ψ : E) (norm : ⟪ψ,ψ⟫ = 1) (c : ℝ) (val : ⟪ψ,L ψ⟫ = c) :
    c^2 ≤ ⟪ψ,Y (X ψ)⟫ ∧ c^3*(⟪ψ,X ψ⟫ - c) ≤ 4*(⟪ψ,Y (X ψ)⟫ - c^2) := by
  have lo : 0 ≤ c := val ▸ pos ψ
  have hi : c ≤ 1 := by linarith only [val, lx ψ, cx ψ, norm]
  have cut (A : E →ₗ[ℝ] E) (sa : A.IsSymmetric)
      (la : ∀ u, ⟪u,L u⟫ ≤ ⟪u,A u⟫) (ca : ∀ u, ⟪u,A u⟫ ≤ ⟪u,u⟫) :
      ‖A ψ - L ψ‖^2 ≤ ⟪ψ,A ψ⟫ - c := by
    rw [← val, ← inner_sub_right]
    apply leakage (A-L) (sa.sub sl)
    · intro u
      simpa only [LinearMap.sub_apply, inner_sub_right, sub_nonneg] using la u
    · intro u
      simp only [LinearMap.sub_apply, inner_sub_right]
      exact (sub_le_self _ (pos u)).trans (ca u)
  have balance : ‖Z ψ - c • ψ‖^2 + 2*c*⟪Z ψ - L ψ, ψ⟫ =
      ⟪ψ,Y (X ψ)⟫ - c^2 := by
    rw [← real_inner_self_eq_norm_sq, comm, ← sz ψ (Z ψ), inner_sub_left,
       inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
       real_inner_smul_left, inner_smul_right, inner_smul_right,
       norm, ← sz ψ ψ, sl ψ ψ, val]
    ring
  have hw : ‖Z ψ - L ψ‖^2 ≤ ⟪Z ψ - L ψ, ψ⟫ := by
    rw [real_inner_comm, inner_sub_right, val]
    exact cut Z sz lz cz
  constructor
  · exact sub_nonneg.mp (balance ▸ add_nonneg (sq_nonneg _)
      (mul_nonneg (by positivity) ((sq_nonneg _).trans hw)))
  rw [← balance]
  apply loss ψ (X ψ - L ψ) (Z ψ - c • ψ) (Z ψ - L ψ) c _ lo hi (cut X sx lx cx) hw
  have red : X ψ - L ψ + (Z ψ - c • ψ) + c • ψ - (Z ψ - L ψ) = X ψ := by abel
  rw [red]
  have b1 : 0 ≤ ⟪c • ψ - X ψ,L (c • ψ - X ψ)⟫ := pos _
  rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_left, inner_smul_right, inner_smul_right,
    val, ← sl ψ (X ψ), real_inner_comm (X ψ) (L ψ)] at b1
  have b2 := ly (X ψ)
  rw [comm, ← sz, ← xz, real_inner_comm (Z ψ) (X (Z ψ))] at b2
  have b3 := cx (Z ψ - c • ψ)
  rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_left, inner_smul_right, inner_smul_right,
    ← sx ψ (Z ψ), real_inner_comm (X ψ) (Z ψ), real_inner_self_eq_norm_sq] at b3
  rw [inner_sub_left, real_inner_comm (X ψ) (Z ψ), real_inner_comm (X ψ) (L ψ)]
  linarith only [b1, b2, b3]

/-- The normalized effect g E g has a partial trace bound because
g=2/(1+K), where K is the scaled partial trace. On a vector ψ set
v=(g-I)ψ, so K(ψ+v)=ψ-v. The score controls a channel extraction. -/
theorem extract (A K : E →ₗ[ℝ] E) (sk : K.IsSymmetric)
    (pos : ∀ u, 0 ≤ ⟪u,A u⟫) (cap : ∀ u, ⟪u,A u⟫ ≤ ⟪u,u⟫)
    (pk : ∀ u, 0 ≤ ⟪u,K u⟫)
    (ψ v : E) (inv : K (ψ + v) = ψ - v) :
    2 * ⟪ψ,A ψ⟫ - ⟪ψ,K ψ⟫ ≤ ⟪ψ + v,A (ψ + v)⟫ := by
  have fact : ⟪ψ,K ψ⟫ = ⟪ψ-v,ψ-v⟫ + ⟪v,K v⟫ := by
    have hi := congrArg (fun u => ⟪ψ-v,u⟫) inv
    change ⟪ψ-v,K (ψ+v)⟫ = _ at hi
    rw [map_add, inner_add_right, inner_sub_left, inner_sub_left, ← sk ψ v,
      real_inner_comm (K ψ) v] at hi
    linarith
  have hc := cap (ψ-v)
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right] at hc
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, fact]
  linarith only [hc, pk v, pos v]

/-- Divide by D for the diagonal probability and by D for the
independent probability on the chosen teleportation path. -/
theorem feedback (s b D U : ℝ) (hd : 0 < D) (hs : 0 ≤ s) (top : s ≤ 1)
    (path : (s/D)^3*(U/D - s/D) ≤ 4*(b/D - (s/D)^2)) :
    s^2/D + (U-1)*s^3/(4*D^3) ≤ b := by
  have scale : 0 < 4 / D := by positivity
  refine le_of_mul_le_mul_left ?_ scale
  have low : (s/D)^3*((U-1)/D) ≤ (s/D)^3*(U/D - s/D) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow] at path low ⊢
  norm_num at *
  rw [← inv_pow]
  linarith only [path,low]

/-- Balance the equal-input and distinct-input tests, allowing two-sided error.
Here k is the additional loss from using a nontrivial reverse message. -/
theorem score (s b D N k : ℝ) (hd : 2 ≤ D) (hn : 1 < N)
    (hs : 0 ≤ s) (top : s ≤ 1) (hk : 0 ≤ k) (small : 3*k ≤ 1-2/D)
    (charge : s^2/D + k*s^3 ≤ b) :
    1/2 + N/(2*(N-1))*(s-b) ≤ 1 - (N-D)/(2*D*(N-1)) - N/(2*(N-1))*k := by
  have hd' : 0 < D := by linarith
  have hn' : 0 < N-1 := by linarith
  have cub : 1-s^3 ≤ 3*(1-s) := by
    nlinarith only [mul_nonneg (sq_nonneg (1-s)) (show 0 ≤ s+2 by linarith)]
  have best : s-b ≤ 1-1/D-k := by
    have h := mul_le_mul_of_nonneg_right small (sub_nonneg.mpr top)
    have hsq : 0 ≤ (1-s)^2/D := by positivity
    simp only [div_eq_mul_inv] at h hsq charge ⊢
    linarith only [charge, h, hsq, mul_le_mul_of_nonneg_left cub hk]
  apply le_trans (add_le_add_left
    (mul_le_mul_of_nonneg_left best (by positivity : 0 ≤ N/(2*(N-1)))) (1/2))
  apply le_of_eq
  field_simp
  ring

end ComparingTwoNames
