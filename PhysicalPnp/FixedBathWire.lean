import PhysicalPnp.HotChain

/-! An equality path at fixed fugacity one half implements a variable endpoint coupling.
This is a finite two-endpoint example of the Ising decoration transformation.
[Fisher, 1959](https://doi.org/10.1103/PhysRev.113.969) -/
namespace PhysicalPnp.FixedBathWire

/-- A path has n internal spins and n+1 fixed-strength bonds. -/
def radix (n : ℕ) : ℕ := (3^(n+1)+1)/2

def weight (n : ℕ) (bad : Bool) : ℚ :=
  Gibbs.partition (HotChain.energy n bad false) (1/2)

def scale (n : ℕ) : ℚ := weight n false

theorem scale_pos (n : ℕ) : 0 < scale n :=
  Gibbs.partition_pos _ (by norm_num)

theorem twice_radix (n : ℕ) : 2*radix n = 3^(n+1)+1 := by
  obtain ⟨k, hk⟩ : Odd ((3:ℕ)^(n+1)) := (show Odd (3:ℕ) from ⟨1, rfl⟩).pow
  unfold radix
  omega

/-- The residue range grows at least exponentially in the number of internal spins. -/
theorem radix_lower (n : ℕ) : 2^n ≤ radix n - 1 := by
  have eq := twice_radix n
  rw [pow_succ] at eq
  have le := Nat.pow_le_pow_left (by decide : 2 ≤ 3) n
  have pos : 0 < (3:ℕ)^n := by positivity
  omega

theorem radix_gt (n : ℕ) : 1 < radix n := by
  have h := radix_lower n
  have pos : 0 < (2:ℕ)^n := by positivity
  omega

theorem radix_upper (n : ℕ) : radix n ≤ 2^(2*(n+1)) := by
  have eq := twice_radix n
  have pos : 0 < (3:ℕ)^(n+1) := by positivity
  calc radix n ≤ 3^(n+1) := by omega
       _ ≤ 4^(n+1) := Nat.pow_le_pow_left (by decide) _
       _ = 2^(2*(n+1)) := by rw [pow_mul]; rfl

private theorem scaled_weights (n : ℕ) :
    scale n * (2:ℚ)^(n+1) = radix n ∧
      weight n true * (2:ℚ)^(n+1) = radix n - 1 := by
  have gap := HotChain.gap n (1/2:ℚ)
  have total := HotChain.total n (1/2:ℚ)
  change scale n - weight n true = _ at gap
  change scale n + weight n true = _ at total
  have diff : (scale n - weight n true) * (2:ℚ)^(n+1) = 1 := by
    rw [gap, ← mul_pow]
    norm_num
  have sum : (scale n + weight n true) * (2:ℚ)^(n+1) = 3^(n+1) := by
    rw [total, ← mul_pow]
    norm_num
  have eq : 2*(radix n:ℚ) = 3^(n+1)+1 := by exact_mod_cast twice_radix n
  constructor <;> nlinarith only [diff, sum, eq]

/-- The common partition factor can be computed from the length alone. -/
theorem scale_exact (n : ℕ) : scale n = (radix n:ℚ)/2^(n+1) :=
  (eq_div_iff (by positivity)).2 (scaled_weights n).1

theorem weight_eq (n : ℕ) (bad : Bool) :
    weight n bad = scale n * (HotReadout.fugacity (radix n))^(if bad then 1 else 0 : ℕ) := by
  cases bad with
  | false => simp [scale]
  | true =>
    simp only [if_true, pow_one]
    have qpos : 0 < radix n := Nat.zero_lt_of_lt (radix_gt n)
    have hq : (radix n:ℚ) ≠ 0 := by exact_mod_cast qpos.ne'
    have hd : (2:ℚ)^(n+1) ≠ 0 := by positivity
    rw [(eq_div_iff hd).2 (scaled_weights n).2, scale_exact, HotReadout.fugacity_eq qpos]
    field_simp
    ring

/-- The mismatch-to-match partition ratio for the fixed bath. -/
theorem ratio (n : ℕ) :
    weight n true / scale n = ((3:ℚ)^(n+1)-1)/(3^(n+1)+1) := by
  rw [weight_eq, if_pos rfl, pow_one, mul_div_cancel_left₀ _ (scale_pos n).ne',
    HotReadout.fugacity_eq (Nat.zero_lt_of_lt (radix_gt n))]
  have hq : (radix n:ℚ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt (radix_gt n)).ne'
  have hd : (3:ℚ)^(n+1)+1 ≠ 0 := by positivity
  have eq : 2*(radix n:ℚ) = 3^(n+1)+1 := by exact_mod_cast twice_radix n
  field_simp
  nlinarith only [eq]

/-- Flipping both endpoint bits preserves the partition at every fugacity. -/
theorem partition_flip {R : Type*} [CommRing R] (n : ℕ) (l r : Bool) (z : R) :
    HotChain.partition n (!l) (!r) z = HotChain.partition n l r z := by
  induction n generalizing l r with
  | zero => cases l <;> cases r <;> simp [HotChain.partition, HotChain.energy, HotChain.mismatch]
  | succ n ih =>
    have atFalse := ih true r
    have atTrue := ih false r
    simp only [Bool.not_true, Bool.not_false] at atFalse atTrue
    rw [HotChain.step, HotChain.step, atFalse, atTrue]
    cases l <;> simp [HotChain.mismatch, add_comm]

/-- The effective interaction depends only on whether the two endpoints disagree. -/
theorem endpoints (n : ℕ) (left right : Bool) :
    Gibbs.partition (HotChain.energy n left right) (1/2) =
      scale n * (HotReadout.fugacity (radix n))^(HotChain.mismatch left right) := by
  have same := weight_eq n false
  have diff := weight_eq n true
  cases left <;> cases right
  · simpa [HotChain.mismatch, weight] using same
  · change HotChain.partition n false true (1/2:ℚ) = _
    rw [← partition_flip n false true]
    simpa [HotChain.mismatch, weight, HotChain.partition, Gibbs.partition] using diff
  · simpa [HotChain.mismatch, weight] using diff
  · change HotChain.partition n true true (1/2:ℚ) = _
    rw [← partition_flip n true true]
    simpa [HotChain.mismatch, weight, HotChain.partition, Gibbs.partition] using same

#guard (radix 0, radix 1) == (2, 5)
#guard (weight 0 false, weight 0 true) == (1, 1/2)
#guard (weight 1 false, weight 1 true) == (5/4, 1)

end PhysicalPnp.FixedBathWire
