import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
Taking no moments between distinct mask classes, then changing the signs
of the surviving moments, preserves positive semidefiniteness. The rank
cannot fall. All signs are indexed by actual monomials.
-/

noncomputable section

namespace MomentBlocksOnTheOldSignedPrefixes

open Matrix Finset

variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq C]
  (g : I → C) (s : I → ℝ) (A : Matrix I I ℝ)

def pick (c : C) (x : I → ℝ) : I → ℝ :=
  fun i => if g i = c then s i * x i else 0

def switched : Matrix I I ℝ := of fun i j =>
  if g i = g j then s i * s j * A i j else 0

theorem quadratic (x : I → ℝ) :
    star x ⬝ᵥ (switched g s A) *ᵥ x =
      ∑ c, star (pick g s c x) ⬝ᵥ A *ᵥ pick g s c x := by
  simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, mul_sum]
  rw [sum_comm (s := (univ : Finset C))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := (univ : Finset C))]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single (g i)]
  · by_cases h : g i = g j
    · simp [switched, pick, h]; ring
    · simp [switched, pick, h, Ne.symm h]
  · intro c _ ne
    simp [pick, Ne.symm ne]
  · simp

theorem positive (h : A.PosSemidef) : (switched g s A).PosSemidef := by
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    have eq : A j i = A i j := by
      simpa using congrArg (fun M => M i j) h.1.eq
    by_cases a : g i = g j
    · simp [conjTranspose_apply, switched, a, eq, mul_comm]
    · simp [conjTranspose_apply, switched, a, Ne.symm a]
  · rw [quadratic]
    exact sum_nonneg fun _ _ => h.2 _

theorem kernel (h : A.PosSemidef) (x : I → ℝ)
    (z : (switched g s A) *ᵥ x = 0) : A *ᵥ (s * x) = 0 := by
  have q := quadratic g s A x
  rw [z, dotProduct_zero] at q
  have each : ∀ c, A *ᵥ pick g s c x = 0 := by
    intro c
    apply (h.dotProduct_mulVec_zero_iff _).mp
    exact (sum_eq_zero_iff_of_nonneg (fun b _ => h.2 (pick g s b x))).mp q.symm c
      (mem_univ _)
  funext i
  change ∑ j, A i j * (s j * x j) = 0
  have a : ∑ c, ∑ j, A i j * (pick g s c x j) = 0 := by
    apply sum_eq_zero
    exact fun c _ => congrFun (each c) i
  rw [sum_comm] at a
  rw [← a]
  apply sum_congr rfl
  intro j _
  simp [pick]

theorem kerBound [DecidableEq I] (h : A.PosSemidef) (units : ∀ i, s i * s i = 1) :
    Module.finrank ℝ (LinearMap.ker (switched g s A).mulVecLin) ≤
      Module.finrank ℝ (LinearMap.ker A.mulVecLin) := by
  let f : (LinearMap.ker (switched g s A).mulVecLin) →ₗ[ℝ]
      (LinearMap.ker A.mulVecLin) :=
    { toFun := fun x => ⟨s * x.val, kernel g s A h x.val x.property⟩
      map_add' := fun x y => by
        apply Subtype.ext
        exact mul_add s x.val y.val
      map_smul' := fun c x => by
        apply Subtype.ext
        funext i
        change s i * (c * x.val i) = c * (s i * x.val i)
        ring }
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  intro x y eq
  apply Subtype.ext
  funext i
  have same : s i * x.val i = s i * y.val i :=
    congrArg (fun v => v.val i) eq
  have a := congrArg (fun t => s i * t) same
  simpa only [← mul_assoc, units, one_mul] using a

section Moments

variable {W : Type} (grade : W → C) (phase : W → ℝ) (pair : I → I → W)
    (one : W) (L : W → ℝ)

def twist (a : W) := if grade a = grade one then phase a * L a else 0

omit [Fintype I] [Fintype C] in
theorem represents
    (same : ∀ i j, grade (pair i j) = grade one ↔ g i = g j)
    (factor : ∀ i j, g i = g j → phase (pair i j) = s i * s j) :
    of (fun i j => twist grade phase one L (pair i j)) =
      switched g s (of fun i j => L (pair i j)) := by
  ext i j
  by_cases a : g i = g j
  · simp [twist, switched, same, factor i j a, a]
  · simp [twist, switched, same, a]

end Moments

#print axioms positive
#print axioms kerBound
#print axioms represents
end MomentBlocksOnTheOldSignedPrefixes
