import PhysicalPnp.QuantumSearchMixedAdviceRank

/-! Depolarizing noise in the advice register of the four-address search
device. Its success probability reads exactly one diagonal entry of the
input density matrix, including preparations with off-diagonal coherence. -/
namespace PhysicalPnp.QuantumSearchMixedAdvice

open QuantumSearchRegister (Memory finalState mode mode_norm)
open QuantumSearchRegisterFour (deviceAt)
open private rows rows_apply rows_symm reflectRow reflect_marked load_at
  from PhysicalPnp.QuantumSearchRegisterFour
open scoped InnerProductSpace ComplexOrder

noncomputable section
variable {A B X : Type*} [Fintype A] [Fintype B] [Fintype X]
  [DecidableEq A] [DecidableEq B] [DecidableEq X]

omit [DecidableEq A] in
theorem marked_amplitude (e : A × B ≃ X) (four : Fintype.card B = 4) (z : Memory A) (a : A) (b : B) :
    finalState (deviceAt e four) 1 (e (a,b)) z (e (a,b)) = z a := by
  let q := QuantumSearchHybrid.flip (e (a,b)) ((deviceAt e four).load z)
  have row : rows e q a = z a • QuantumSearchHybrid.flip b (QuantumSearchOne.uniform Finset.univ) := by
    ext1 j
    change rows e (QuantumSearchHybrid.flip _ _) a j = _
    rw [rows_apply]
    change (if e (a,j) = e (a,b) then -_ else _) = _
    simp only [e.injective.eq_iff, Prod.mk.injEq, true_and, load_at]
    by_cases same : j=b
    · subst j; simp [QuantumSearchHybrid.flip, QuantumSearchHybrid.pack, PiLp.smul_apply]
    · simp [QuantumSearchHybrid.flip, QuantumSearchHybrid.pack, PiLp.smul_apply, same]
  change (rows e).symm _ (e (a,b)) = _
  rw [rows_symm, e.symm_apply_apply]
  change reflectRow B (rows e q a) b = _
  rw [row, map_smul, reflect_marked four]
  simp [PiLp.smul_apply, mode, EuclideanSpace.single_apply]

theorem marked_effect (e : A × B ≃ X) (four : Fintype.card B = 4) (a : A) (b : B) :
    gram (readMap (deviceAt e four) 1 (e (a,b))) =
      Matrix.diagonal (fun j => if j=a then (1:ℂ) else 0) := by
  ext i j
  change ⟪finalState (deviceAt e four) 1 (e (a,b)) (mode i) (e (a,b)),
    finalState (deviceAt e four) 1 (e (a,b)) (mode j) (e (a,b))⟫_ℂ = _
  rw [marked_amplitude, marked_amplitude]
  by_cases same : i=j
  · subst j
    by_cases eq : i=a
    · subst i; simp [mode, EuclideanSpace.single_apply, RCLike.inner_apply]
    · simp [mode, EuclideanSpace.single_apply, RCLike.inner_apply, eq, Ne.symm eq]
  · rw [Matrix.diagonal_apply_ne _ same]
    by_cases eq : a=i
    · subst i; simp [mode, EuclideanSpace.single_apply, RCLike.inner_apply, same, Ne.symm same]
    · simp [mode, EuclideanSpace.single_apply, RCLike.inner_apply, eq, Ne.symm eq]

theorem marked_born (e : A × B ≃ X) (four : Fintype.card B = 4) (M : Matrix A A ℂ) (a : A) (b : B) :
    born (deviceAt e four) M 1 (e (a,b)) = (M a a).re := by
  rw [born, marked_effect]
  simp [Matrix.trace, Matrix.mul_diagonal, mul_ite]

omit [DecidableEq A] in
private theorem card_pos (a : A) : 0 < (Fintype.card A : ℝ) := by
  exact_mod_cast Fintype.card_pos_iff.mpr ⟨a⟩

def noisyWeight (a : A) (η : ℝ) (j : A) : ℝ :=
  (if j=a then 1-η else 0) + η / Fintype.card A

def noisyBasis (a : A) (η : ℝ) (nonneg : 0 ≤ η) (le_one : η ≤ 1) : Ensemble A A where
  weight := noisyWeight a η
  nonneg j := add_nonneg (by split <;> linarith) (div_nonneg nonneg (card_pos a).le)
  mass := by
    rw [show (∑ j, noisyWeight a η j) =
      (∑ j : A, if j=a then 1-η else 0) + ∑ _ : A, η/(Fintype.card A : ℝ) by
        exact Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp [(card_pos a).ne']
  ket := mode
  unit := mode_norm

def depolarized (a : A) (η : ℝ) (nonneg : 0 ≤ η) (le_one : η ≤ 1) : Density A :=
  density (noisyBasis a η nonneg le_one)

theorem noisy_diagonal (a : A) (η : ℝ) (hz : 0 ≤ η) (ho : η ≤ 1) :
    (depolarized a η hz ho).op = Matrix.diagonal (fun j => (noisyWeight a η j : ℂ)) := by
  ext i j
  change (matrix (noisyBasis a η hz ho)) i j = _
  rw [matrix, Matrix.sum_apply]
  by_cases eq : i=j
  · subst j
    rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [outer, noisyBasis, mode, EuclideanSpace.single_apply]
    · intro k _ hk
      simp [outer, noisyBasis, mode, EuclideanSpace.single_apply, hk, Ne.symm hk]
  · rw [Matrix.diagonal_apply_ne _ eq]
    apply Finset.sum_eq_zero
    intro k _
    by_cases aeq : k=i
    · subst k
      simp [outer, noisyBasis, mode, EuclideanSpace.single_apply, eq, Ne.symm eq]
    · simp [outer, noisyBasis, mode, EuclideanSpace.single_apply, aeq, Ne.symm aeq]

/-- The preparation is exactly (1-η)|a⟩⟨a| + (η/d)I on the input register. -/
theorem noisy_matrix (a : A) (η : ℝ) (hz : 0 ≤ η) (ho : η ≤ 1) :
    (depolarized a η hz ho).op =
      ((1-η : ℝ) : ℂ) • outer (mode a) + ((η / Fintype.card A : ℝ) : ℂ) • (1 : Matrix A A ℂ) := by
  rw [noisy_diagonal]
  ext i j
  by_cases x : i=a <;> by_cases y : j=a <;> by_cases eq : i=j <;>
    simp_all [noisyWeight, Matrix.diagonal_apply, Matrix.one_apply, outer,
      mode, EuclideanSpace.single_apply, Matrix.smul_apply]

theorem noisy_rank (a : A) (η : ℝ) (pos : 0 < η) (ho : η ≤ 1) :
    (depolarized a η pos.le ho).op.rank = Fintype.card A := by
  have positive (j : A) : 0 < noisyWeight a η j :=
    add_pos_of_nonneg_of_pos (by split <;> linarith) (div_pos pos (card_pos a))
  rw [noisy_diagonal, Matrix.rank_diagonal]
  apply Fintype.card_congr (Equiv.subtypeUnivEquiv _)
  intro j
  exact_mod_cast (positive j).ne'

theorem noisy_success (e : A × B ≃ X) (four : Fintype.card B = 4) (a : A) (b : B)
    (η : ℝ) (hz : 0 ≤ η) (ho : η ≤ 1) :
    born (deviceAt e four) (depolarized a η hz ho).op 1 (e (a,b)) = 1-η+η/Fintype.card A := by
  rw [marked_born, noisy_diagonal, Matrix.diagonal_apply_eq, Complex.ofReal_re]
  simp [noisyWeight]

/-- At fixed d > 1 the exact threshold for this device is η ≤ d/(5(d−1)). -/
theorem noisy_four_fifths_iff (e : A × B ≃ X) (four : Fintype.card B = 4) (a : A) (b : B)
    (η : ℝ) (hz : 0 ≤ η) (ho : η ≤ 1) (dim : 1 < Fintype.card A) :
    4/5 ≤ born (deviceAt e four) (depolarized a η hz ho).op 1 (e (a,b)) ↔
      η ≤ (Fintype.card A : ℝ) / (5*((Fintype.card A : ℝ)-1)) := by
  let D : ℝ := Fintype.card A
  have big : 1 < D := by dsimp [D]; exact_mod_cast dim
  have pos : 0 < D := by linarith
  rw [noisy_success]
  change 4/5 ≤ 1-η+η/D ↔ η ≤ D/(5*(D-1))
  rw [le_div_iff₀ (mul_pos (by norm_num : 0 < (5:ℝ)) (sub_pos.mpr big))]
  rw [← mul_le_mul_iff_of_pos_right pos]
  have cancel := div_mul_cancel₀ η pos.ne'
  constructor <;> intro h <;> nlinarith only [h,cancel]

theorem noisy_imperfect (e : A × B ≃ X) (four : Fintype.card B = 4) (a : A) (b : B)
    (η : ℝ) (hz : 0 < η) (ho : η ≤ 1) (dim : 1 < Fintype.card A) :
    born (deviceAt e four) (depolarized a η hz.le ho).op 1 (e (a,b)) < 1 := by
  rw [noisy_success]
  have big : 1 < (Fintype.card A : ℝ) := by exact_mod_cast dim
  linarith [div_lt_self hz big]

theorem singleton_noise (e : A × B ≃ X) (four : Fintype.card B = 4) (a : A) (b : B)
    (η : ℝ) (hz : 0 ≤ η) (ho : η ≤ 1) (dim : Fintype.card A = 1) :
    born (deviceAt e four) (depolarized a η hz ho).op 1 (e (a,b)) = 1 := by
  rw [noisy_success, dim]; push_cast; ring

private theorem raw_address (e : A × B ≃ X) (four : Fintype.card B = 4) (x : X)
    (η : ℝ) (hz : 0 ≤ η) (ho : η ≤ 1) :
    born (deviceAt e four) (depolarized (e.symm x).1 η hz ho).op 1 x =
      1-η+η/Fintype.card A := by
  obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective x
  rw [e.symm_apply_apply]
  exact noisy_success e four a b η hz ho

set_option maxRecDepth 4096 in
theorem noisy_binary (n : ℕ) (x : QuantumSearchAdvice.Bits (n+2)) (η : ℝ) (hz : 0≤η) (ho : η≤1) :
    born (QuantumSearchRegisterFour.binaryDevice n)
      (depolarized (QuantumSearchOne.leading x) η hz ho).op 1 x = 1-η+η/(2:ℝ)^n := by
  have eq := raw_address (A:=QuantumSearchAdvice.Bits n) (B:=QuantumSearchAdvice.Bits 2)
    (X:=QuantumSearchAdvice.Bits (n+2)) (Fin.appendEquiv n 2)
    (by simp [QuantumSearchAdvice.Bits, Fintype.card_fun]) x η hz ho
  change born (QuantumSearchRegisterFour.binaryDevice n)
    (depolarized (QuantumSearchOne.leading x) η hz ho).op 1 x =
      1-η+η/Fintype.card (QuantumSearchAdvice.Bits n) at eq
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using eq

set_option maxRecDepth 4096 in
/-- With twenty percent depolarization the 98-qubit register has full rank and
still returns the entire 100-bit target with probability strictly above 4/5. -/
theorem hundred_noisy (x : QuantumSearchAdvice.Bits 100) :
    let ρ := depolarized (QuantumSearchOne.leading x) (1/5) (by norm_num) (by norm_num)
    ρ.op.rank = 2^98 ∧ born (QuantumSearchRegisterFour.binaryDevice 98) ρ.op 1 x =
      4/5+1/(5*(2:ℝ)^98) ∧ 4/5 < born (QuantumSearchRegisterFour.binaryDevice 98) ρ.op 1 x := by
  dsimp only
  constructor
  · calc
      _ = Fintype.card (QuantumSearchAdvice.Bits 98) :=
        noisy_rank (A:=QuantumSearchAdvice.Bits 98) (QuantumSearchOne.leading x) (1/5) (by norm_num) (by norm_num)
      _ = 2^98 := by simp [QuantumSearchAdvice.Bits, Fintype.card_fun]
  · rw [noisy_binary]
    norm_num

end
end PhysicalPnp.QuantumSearchMixedAdvice
