import PhysicalPnp.SignedCutCoarea

/-!
A chain has `n` unit conductances and an active endpoint coupling of signed
conductance `-h`. At fixed endpoint voltage, uniform voltage drops minimize
the quadratic energy. A binary voltage with different endpoints must pay for
at least one complete unit drop. Both minima are attained.

The corresponding general effective-resistance criterion appears in Theorem
III.3 of D. Zelazo and M. Bürger, *On the Definiteness of the Weighted Laplacian
and its Connection to Effective Resistance*, https://arxiv.org/abs/1408.2187.
The proof below computes the path case directly by completing the square.
-/

namespace PhysicalPnp.SignedCutResistor

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

abbrev FieldOn (n : ℕ) (K : Type*) := Fin (n+1) → K

def drop (v : FieldOn n K) (i : Fin n) := v i.succ - v i.castSucc

def span (v : FieldOn n K) := v (Fin.last n) - v 0

def elastic (h : K) (v : FieldOn n K) := (∑ i, (drop v i)^2) - h * (span v)^2

def variation (h : K) (v : FieldOn n K) := (∑ i, |drop v i|) - h * |span v|

theorem telescopes (v : FieldOn n K) : ∑ i, drop v i = span v := by
  simp only [drop, span, Finset.sum_sub_distrib]
  linarith [Fin.sum_univ_castSucc v, Fin.sum_univ_succ v]

/-- The excess over the minimum at prescribed endpoints is an explicit sum
of squared deviations from the average voltage drop. -/
theorem dirichlet {n : ℕ} (hn : 0 < n) (h : K) (v : FieldOn n K) :
    elastic h v = (∑ i, (drop v i - span v / n)^2) + (1/(n : K)-h)*(span v)^2 := by
  have nz : (n : K) ≠ 0 := by exact_mod_cast hn.ne'
  have expand (x a : K) : (x-a)^2 = x^2 - (2*a)*x + a^2 := by ring
  simp only [elastic, expand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, telescopes, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [nz]
  ring

theorem elastic_lower {n : ℕ} (hn : 0 < n) (h : K) (v : FieldOn n K) :
    (1/(n : K)-h)*(span v)^2 ≤ elastic h v := by
  rw [dirichlet hn]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- At criticality the zero modes are precisely the fields of uniform slope. -/
theorem critical_null {n : ℕ} (hn : 0 < n) (v : FieldOn n K) :
    elastic (1/(n : K)) v = 0 ↔ ∀ i, drop v i = span v / n := by
  rw [dirichlet hn]
  simp only [sub_self, zero_mul, add_zero, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => sq_nonneg (drop v i - span v / n)), Finset.mem_univ,
    forall_true_left, sq_eq_zero_iff, sub_eq_zero]

def affine (n : ℕ) (a b : K) (i : Fin (n+1)) := a + (b-a) * (i.val : K) / n

theorem affine_ends {n : ℕ} (hn : 0 < n) (a b : K) :
    affine n a b 0 = a ∧ affine n a b (Fin.last n) = b := by
  have nz : (n : K) ≠ 0 := by exact_mod_cast hn.ne'
  simp [affine, nz]

theorem affine_drop (a b : K) (i : Fin n) :
    drop (affine n a b) i = (b-a)/n := by
  simp only [drop, affine, Fin.val_succ, Fin.coe_castSucc, Nat.cast_add, Nat.cast_one]
  ring

theorem affine_elastic {n : ℕ} (hn : 0 < n) (h a b : K) :
    elastic h (affine n a b) = (1/(n : K)-h)*(b-a)^2 := by
  obtain ⟨left, right⟩ := affine_ends hn a b
  rw [dirichlet hn]
  simp [span, left, right, affine_drop]

/-- Exact response to fixed endpoint voltages, including negative energies. -/
theorem fixed_ends_minimum {n : ℕ} (hn : 0 < n) (h a b : K) :
    IsLeast {e | ∃ v : FieldOn n K, v 0 = a ∧ v (Fin.last n) = b ∧ elastic h v = e}
      ((1/(n : K)-h)*(b-a)^2) := by
  obtain ⟨left, right⟩ := affine_ends hn a b
  refine ⟨⟨affine n a b, left, right, affine_elastic hn h a b⟩, ?_⟩
  rintro _ ⟨v, v0, vn, rfl⟩
  simpa [span, v0, vn] using elastic_lower hn h v

theorem quadratic_iff {n : ℕ} (hn : 0 < n) (h : K) :
    (∀ v : FieldOn n K, 0 ≤ elastic h v) ↔ h ≤ 1/(n : K) := by
  constructor
  · intro stable
    have lower := stable (affine n 0 1)
    simpa [affine_elastic hn] using lower
  · intro bound v
    exact (mul_nonneg (sub_nonneg.mpr bound) (sq_nonneg _)).trans (elastic_lower hn h v)

theorem span_le_variation (v : FieldOn n K) : |span v| ≤ ∑ i, |drop v i| := by
  rw [← telescopes]
  exact Finset.abs_sum_le_sum_abs _ _

theorem variation_lower (h : K) (v : FieldOn n K) :
    (1-h)*|span v| ≤ variation h v := by
  unfold variation
  linarith [span_le_variation v]

/-- A Boolean cut uses levels zero and one, so its absolute and squared drops
agree on each edge. -/
def bitEnergy (h : K) (x : Fin (n+1) → Bool) :=
  elastic h (SignedCutCoarea.bitField x : FieldOn n K)

private theorem bit_square (x : α → Bool) (i j : α) :
    ((SignedCutCoarea.bitField x i : K) - SignedCutCoarea.bitField x j)^2 =
      |(SignedCutCoarea.bitField x i : K) - SignedCutCoarea.bitField x j| := by
  cases hi : x i <;> cases hj : x j <;> norm_num [SignedCutCoarea.bitField, hi, hj]

theorem bit_eq_variation (h : K) (x : Fin (n+1) → Bool) :
    bitEnergy h x = variation h (SignedCutCoarea.bitField x : FieldOn n K) := by
  simp only [bitEnergy, elastic, variation, drop, span, bit_square]

def step (n : ℕ) (i : Fin (n+1)) : Bool := decide (i.val ≠ 0)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem step_drop (i : Fin n) :
    drop (SignedCutCoarea.bitField (step n) : FieldOn n K) i =
      if i.val = 0 then 1 else 0 := by
  by_cases hi : i.val = 0 <;> simp [drop, SignedCutCoarea.bitField, step, hi]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem step_span {n : ℕ} (hn : 0 < n) :
    span (SignedCutCoarea.bitField (step n) : FieldOn n K) = 1 := by
  simp [span, SignedCutCoarea.bitField, step, hn.ne']

theorem step_energy {n : ℕ} (hn : 0 < n) (h : K) :
    bitEnergy h (step n) = 1-h := by
  have sq_drop (i : Fin n) : (drop (SignedCutCoarea.bitField (step n) : FieldOn n K) i)^2 =
      drop (SignedCutCoarea.bitField (step n) : FieldOn n K) i := by
    rw [step_drop]
    split <;> norm_num
  simp only [bitEnergy, elastic, sq_drop, telescopes, step_span hn, one_pow, mul_one]

theorem binary_iff {n : ℕ} (hn : 0 < n) (h : K) :
    (∀ x : Fin (n+1) → Bool, 0 ≤ bitEnergy h x) ↔ h ≤ 1 := by
  constructor
  · intro stable
    simpa [step_energy hn] using stable (step n)
  · intro bound x
    rw [bit_eq_variation]
    exact (mul_nonneg (sub_nonneg.mpr bound) (abs_nonneg _)).trans (variation_lower _ _)

theorem variation_iff {n : ℕ} (hn : 0 < n) (h : K) :
    (∀ v : FieldOn n K, 0 ≤ variation h v) ↔ h ≤ 1 := by
  constructor
  · intro stable
    apply (binary_iff hn h).mp
    intro x
    rw [bit_eq_variation]
    exact stable _
  · intro bound v
    exact (mul_nonneg (sub_nonneg.mpr bound) (abs_nonneg _)).trans (variation_lower _ _)

/-- The affine test fits in a fixed unit voltage range for every path length. -/
theorem affine_in_band {n : ℕ} (hn : 0 < n) (i : Fin (n+1)) :
    0 ≤ affine n (0 : K) 1 i ∧ affine n (0 : K) 1 i ≤ 1 := by
  have pos : (0 : K) < n := by exact_mod_cast hn
  have index : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
  have nonneg : (0 : K) ≤ i.val := by positivity
  simpa [affine] using And.intro
    (div_nonneg nonneg pos.le)
    ((div_le_one pos).2 (by exact_mod_cast index : (i.val : K) ≤ n))

theorem fixed_bits_minimum {n : ℕ} (hn : 0 < n) (h : K) :
    IsLeast {e | ∃ x : Fin (n+1) → Bool,
      x 0 = false ∧ x (Fin.last n) = true ∧ bitEnergy h x = e} (1-h) := by
  refine ⟨⟨step n, by simp [step], by simp [step, hn.ne'], step_energy hn h⟩, ?_⟩
  rintro _ ⟨x, left, right, rfl⟩
  rw [bit_eq_variation]
  simpa [span, SignedCutCoarea.bitField, left, right] using
    variation_lower h (SignedCutCoarea.bitField x : FieldOn n K)

/-- Positive successive bonds and a negative endpoint bond. The edge type
keeps the two parallel bonds distinct in the one-step case. -/
def network (n : ℕ) : SignedCut.Network (Fin (n+1)) (Option (Fin n)) where
  left  | none => Fin.last n | some i => i.succ
  right | none => 0 | some i => i.castSucc
  negative | none => true | some _ => false

omit [IsStrictOrderedRing K] in
theorem network_variation (v : FieldOn n K) :
    SignedCutCoarea.variation (network n) (fun _ => false) v = variation 1 v := by
  rw [SignedCutCoarea.variation, Fintype.sum_option]
  change ((-1 : ℤ) : K) * |span v| + (∑ i : Fin n, ((1 : ℤ) : K) * |drop v i|) =
    (∑ i, |drop v i|) - 1 * |span v|
  simp only [Int.cast_neg, Int.cast_one, neg_one_mul, one_mul]
  ring

theorem unit_weight (x : Fin (n+1) → Bool) :
    (SignedCut.weight (network n) (fun _ => false) x : K) = bitEnergy (1 : K) x := by
  rw [← SignedCutCoarea.variation_bit, network_variation, bit_eq_variation]

theorem flat_energy (n : ℕ) : SignedCut.energy (network n) (fun _ => false) = 1 := by
  rw [SignedCut.energy, Fintype.sum_option]
  change 1 + (∑ _ : Fin n, (0 : ℕ)) = 1
  simp

theorem flat_ground {n : ℕ} (hn : 0 < n) (x : Fin (n+1) → Bool) :
    1 ≤ SignedCut.energy (network n) x := by
  conv_lhs => rw [← flat_energy n]
  apply (SignedCut.optimal_iff (network n) (fun _ => false)).mp _ x
  intro S
  have stable := (binary_iff hn (1 : ℚ)).2 le_rfl S
  rw [← unit_weight] at stable
  exact_mod_cast stable

/-- The all-equal spin is an actual ground state while a bounded affine
voltage has negative quadratic energy as soon as the path has two bonds. -/
theorem unit_separation {n : ℕ} (hn : 1 < n) :
    (∀ x : Fin (n+1) → Bool, 1 ≤ SignedCut.energy (network n) x) ∧
      (∀ i, 0 ≤ affine n (0 : K) 1 i ∧ affine n (0 : K) 1 i ≤ 1) ∧
      elastic 1 (affine n (0 : K) 1) < 0 := by
  have pos : 0 < n := by omega
  refine ⟨flat_ground pos, affine_in_band pos, ?_⟩
  have one : (1 : K) < n := by exact_mod_cast hn
  have inv_lt : 1/(n : K) < 1 := (div_lt_one (lt_trans zero_lt_one one)).mpr one
  simpa [affine_elastic pos] using sub_neg.mpr inv_lt

end PhysicalPnp.SignedCutResistor
