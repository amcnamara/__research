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

end PhysicalPnp.SignedCutResistor
