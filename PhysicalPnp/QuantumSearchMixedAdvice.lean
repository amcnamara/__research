import PhysicalPnp.QuantumSearchRegisterExact
import PhysicalPnp.QuantumSearchRegisterFour

/-! The advice register contains a mixture of normalized input kets. The
unobserved component index is summed in the Born probability; the same
loader and query circuit act on every component. -/
namespace PhysicalPnp.QuantumSearchMixedAdvice

open QuantumSearchRegister (Memory Device reader finalState mode mode_norm)
open QuantumSearchAdvice (Bits)

noncomputable section
variable {A X J K : Type*} [Fintype A] [Fintype X] [Fintype J]
  [DecidableEq A] [DecidableEq X] [NormedAddCommGroup K] [InnerProductSpace ℂ K]

structure Ensemble (A J : Type*) [Fintype A] [Fintype J] where
  weight : J → ℝ
  nonneg : ∀ j, 0 ≤ weight j
  mass : ∑ j, weight j = 1
  ket : J → Memory A
  unit : ∀ j, ‖ket j‖ = 1

def success (d : Device A X K) (s : Ensemble A J) (t : ℕ) (i : X) : ℝ :=
  ∑ j, s.weight j * ‖finalState d t i (s.ket j) i‖^2

omit [DecidableEq A] in
/-- Some component occurring with positive probability does at least as well as the mean. -/
theorem supported (s : Ensemble A J) (f : J → ℝ) :
    ∃ j, 0 < s.weight j ∧ (∑ k, s.weight k * f k) ≤ f j := by
  classical
  let supp := Finset.univ.filter (fun j => 0 < s.weight j)
  have occurs : supp.Nonempty := by
    by_contra! empty
    have zero (j : J) : s.weight j = 0 := by
      have : j ∉ supp := fun hk => empty ⟨j,hk⟩
      exact le_antisymm (by simpa [supp] using this) (s.nonneg j)
    have mass := s.mass
    simp [zero] at mass
  obtain ⟨j,hj,best⟩ := supp.exists_max_image f occurs
  refine ⟨j, (Finset.mem_filter.mp hj).2, ?_⟩
  calc
    _ ≤ ∑ k, s.weight k * f j := Finset.sum_le_sum (fun k _ => by
      by_cases hk : 0 < s.weight k
      · exact mul_le_mul_of_nonneg_left (best k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩))
          (s.nonneg k)
      · rw [le_antisymm (le_of_not_gt hk) (s.nonneg k), zero_mul, zero_mul])
    _ = _ := by rw [← Finset.sum_mul, s.mass, one_mul]

omit [DecidableEq A] in
private theorem coordinate_le (d : Device A X K) (z : Memory A) (unit : ‖z‖=1) (t : ℕ) (i : X) :
    ‖finalState d t i z i‖^2 ≤ 1 := by
  have h := PiLp.norm_apply_le (QuantumSearchHybrid.run (reader d z unit) (some i) t) i
  rw [QuantumSearchHybrid.normalized] at h
  rw [QuantumSearchRegister.final_eq d z unit]
  simpa using pow_le_pow_left₀ (norm_nonneg _) h 2

omit [DecidableEq A] in
/-- Individual targets may use different mixing probabilities and different kets. -/
theorem dominates (d : Device A X K) (s : X → Ensemble A J) (t : ℕ) :
    ∃ j : X → J, ∀ i, 0 < (s i).weight (j i) ∧
      success d (s i) t i ≤ ‖finalState d t i ((s i).ket (j i)) i‖^2 := by
  choose j prop using fun i => supported (s i) (fun k => ‖finalState d t i ((s i).ket k) i‖^2)
  exact ⟨j,prop⟩

theorem aggregate (d : Device A X K) (s : X → Ensemble A J) (t : ℕ) :
    (∑ i, success d (s i) t i) ≤ (Fintype.card A : ℝ) * (2*(t:ℝ)+1)^2 := by
  obtain ⟨j,h⟩ := dominates d s t
  exact (Finset.sum_le_sum (fun i _ => (h i).2)).trans
    (QuantumSearchRegister.aggregate d (fun i => (s i).ket (j i)) (fun i => (s i).unit (j i)) t)

theorem dimension (d : Device A X K) (s : X → Ensemble A J) (t : ℕ) (p : ℝ)
    (works : ∀ i, p ≤ success d (s i) t i) :
    p * (Fintype.card X : ℝ) ≤ (Fintype.card A : ℝ) * (2*(t:ℝ)+1)^2 := by
  calc
    _ = ∑ _ : X, p := by simp [mul_comm]
    _ ≤ _ := (Finset.sum_le_sum (fun i _ => works i)).trans (aggregate d s t)

theorem exact_dimension (d : Device A X K) (s : X → Ensemble A J)
    (perfect : ∀ i, success d (s i) 1 i = 1) : Fintype.card X ≤ 4 * Fintype.card A := by
  obtain ⟨j,h⟩ := dominates d s 1
  apply QuantumSearchRegister.exact_dimension d (fun i => (s i).ket (j i)) (fun i => (s i).unit (j i))
  intro i
  unfold QuantumSearchHybrid.success
  rw [← QuantumSearchRegister.final_eq]
  exact le_antisymm (coordinate_le d _ ((s i).unit (j i)) 1 i) ((perfect i).symm.trans_le (h i).2)

def single (z : Memory A) (unit : ‖z‖=1) : Ensemble A Unit where
  weight _ := 1
  nonneg _ := zero_le_one
  mass := by simp
  ket _ := z
  unit _ := unit

omit [DecidableEq A] in
theorem single_success (d : Device A X K) (z : Memory A) (unit : ‖z‖=1) (t : ℕ) (i : X) :
    success d (single z unit) t i = ‖finalState d t i z i‖^2 := by simp [success,single]

theorem attainable (i : A × Fin 4) :
    success (QuantumSearchRegisterFour.device A) (single (mode i.1) (mode_norm i.1)) 1 i = 1 := by
  rw [single_success, QuantumSearchRegisterFour.final_mode]
  simp [mode, EuclideanSpace.single_apply]

theorem hundred_1023 {a t : ℕ} (d : Device (Bits a) (Bits 100) K)
    (s : Bits 100 → Ensemble (Bits a) J) (calls : t≤1023) (works : ∀i, 4/5 ≤ success d (s i) t i) :
    78 ≤ a := by
  obtain ⟨j,h⟩ := dominates d s t
  exact QuantumSearchRegister.hundred_1023 d (fun i => (s i).ket (j i)) (fun i => (s i).unit (j i))
    calls (fun i => (works i).trans (h i).2)

end
end PhysicalPnp.QuantumSearchMixedAdvice
