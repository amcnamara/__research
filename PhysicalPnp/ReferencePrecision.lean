import PhysicalPnp.ReferenceReadout

/-! A finite precision budget for distinguishing the possible rational
populations, measured in binary places on the original probability scale. -/

namespace PhysicalPnp.ReferencePrecision

open HotReadout ReferenceReadout

variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

private theorem bounded_num {X : Type*} [Fintype X] (e : X → ℕ) {C : ℕ} (h : ∀ x, e x ≤ C) (q : ℕ) :
    numerator e C q ≤ Fintype.card X * q^C := by
  calc
    _ ≤ ∑ _ : X, q^C := Finset.sum_le_sum fun a _ => tickets_le (h a) q
    _ = _ := by simp

omit [Nonempty A] [Nonempty B] in
theorem fraction (off : A → ℕ) (on : B → ℕ) {C q : ℕ} (hq : 1<q)
    (bo : ∀ a, off a ≤ C) (bi : ∀ a, on a ≤ C) :
    occupancy off on (fugacity q) =
      (numerator on C q : ℚ) / (numerator off C q + numerator on C q : ℕ) := by
  have qpos : (0:ℚ)<q := by exact_mod_cast (show 0<q by omega)
  rw [Nat.cast_add,numerator_eq _ bi (by omega),numerator_eq _ bo (by omega),← add_mul]
  exact (mul_div_mul_right _ _ (pow_pos qpos C).ne').symm

omit [Nonempty B] in
theorem denominator (off : A → ℕ) (on : B → ℕ) {C q : ℕ} (hq : 1<q)
    (bo : ∀ a, off a ≤ C) (bi : ∀ a, on a ≤ C) :
    (occupancy off on (fugacity q)).den ≤ (Fintype.card A+Fintype.card B)*q^C := by
  let N := numerator on C q
  let D := numerator off C q + numerator on C q
  have eq : occupancy off on (fugacity q) = Rat.divInt N D := by
    rw [Rat.divInt_eq_div]
    exact fraction off on hq bo bi
  have divides : (Rat.divInt N D).den ∣ D := Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
  have pos : 0<fugacity q := by
    unfold fugacity
    exact div_pos (by exact_mod_cast (show 0<q-1 by omega)) (by exact_mod_cast (show 0<q by omega))
  have qpos : (0:ℚ)<q := by exact_mod_cast (show 0<q by omega)
  have npos : 0<(numerator off C q : ℚ) := by
    rw [numerator_eq _ bo (by omega)]
    exact mul_pos (Gibbs.partition_pos _ pos) (pow_pos qpos _)
  have dpos : 0<D := by
    have : 0<numerator off C q := by exact_mod_cast npos
    dsimp [D]; omega
  rw [eq,add_mul]
  exact (Nat.le_of_dvd dpos divides).trans (Nat.add_le_add (bounded_num _ bo q) (bounded_num _ bi q))

/-- The absolute distance of two unequal normalized rational records is bounded below
by the reciprocal product of their reduced denominators. -/
theorem spacing (x y : ℚ) (ne : x ≠ y) :
    1 / ((x.den:ℚ)*y.den) ≤ |x-y| := by
  let k : ℤ := x.num*y.den-y.num*x.den
  have px : (0:ℚ)<x.den := by exact_mod_cast x.den_pos
  have py : (0:ℚ)<y.den := by exact_mod_cast y.den_pos
  have eq : (x-y)*((x.den:ℚ)*y.den) = (k:ℚ) := by
    dsimp [k]
    push_cast
    rw [← Rat.mul_den_eq_num x, ← Rat.mul_den_eq_num y]
    ring
  have kn : k≠0 := by
    intro zero
    have s := mul_ne_zero (sub_ne_zero.mpr ne) (mul_pos px py).ne'
    rw [eq,zero,Int.cast_zero] at s
    exact s rfl
  have iz : (1:ℤ) ≤ |k| := (abs_pos.mpr kn : 0 < |k|)
  have r : (1:ℚ) ≤ |(k:ℚ)| := by exact_mod_cast iz
  rw [← eq,abs_mul,abs_of_pos (mul_pos px py)] at r
  exact (div_le_iff₀ (mul_pos px py)).mpr r

theorem unique_approximation {x y observation : ℚ} {K : ℕ}
    (hx : x.den ≤ K) (hy : y.den ≤ K)
    (ax : |x-observation| < 1/(2*(K:ℚ)^2)) (ay : |y-observation| < 1/(2*(K:ℚ)^2)) : x=y := by
  by_contra ne
  have px : (0:ℚ)<x.den := by exact_mod_cast x.den_pos
  have py : (0:ℚ)<y.den := by exact_mod_cast y.den_pos
  have bound : (x.den:ℚ)*y.den ≤ (K:ℚ)^2 := by rw [sq]; exact_mod_cast Nat.mul_le_mul hx hy
  have lower := (one_div_le_one_div_of_le (mul_pos px py) bound).trans (spacing x y ne)
  have upper := abs_sub_le x observation y
  rw [abs_sub_comm observation y] at upper
  have two : (1:ℚ)/(2*(K:ℚ)^2) + 1/(2*(K:ℚ)^2) = 1/(K:ℚ)^2 := by ring
  linarith only [lower,upper,ax,ay,two]

end PhysicalPnp.ReferencePrecision
