import PhysicalPnp.DetectorPlacementNeighborhood

/-! A binomially weighted count controls updates that may change linearly
many detector sites. At (10k+2) physical sites and radius (k), the number
of possible predecessors is exponentially small compared with (2^{5k}). -/

namespace PhysicalPnp.DetectorPlacement.Neighborhood

open scoped BigOperators symmDiff

variable {I : Type*} [DecidableEq I] [Fintype I]

theorem all_weights (T : Finset I) (z : ℝ) :
    (∑ S : Finset I, z ^ distance S T) = (1+z)^(Fintype.card I) := by
  let e : Finset I ≃ Finset I := (symmDiff_left_involutive T).toPerm _
  calc
    _ = ∑ A : Finset I, z ^ A.card := e.sum_comp (fun A => z^A.card)
    _ = _ := by
      simpa only [Finset.prod_const,Finset.card_univ,Finset.powerset_univ] using
        (Finset.prod_one_add (f:=fun _ : I => z) Finset.univ).symm

theorem ball_weighted (T : Finset I) (r : ℕ) (z : ℝ) (nonnegative : 0≤z) (subunit : z≤1) :
    ((ball T r).card : ℝ) * z^r ≤ (1+z)^(Fintype.card I) := by
  calc
    _ = ∑ _S ∈ ball T r, z^r := by simp
    _ ≤ ∑ S ∈ ball T r, z ^ distance S T := Finset.sum_le_sum fun S mem =>
      pow_le_pow_of_le_one nonnegative subunit ((mem_ball S T r).mp mem)
    _ ≤ ∑ S : Finset I, z ^ distance S T := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => pow_nonneg nonnegative _)
    _ = _ := all_weights T z

theorem ball_eighth (T : Finset I) (r : ℕ) :
    ((ball T r).card : ℝ) ≤ 8^r * (9/8)^(Fintype.card I) := by
  have w := ball_weighted T r (1/8) (by norm_num) (by norm_num)
  have unit : (1/8:ℝ)^r * 8^r=1 := by rw [←mul_pow]; norm_num
  calc
    _ = ((ball T r).card * (1/8:ℝ)^r) * 8^r := by rw [mul_assoc,unit,mul_one]
    _ ≤ (1+1/8:ℝ)^(Fintype.card I)*8^r := mul_le_mul_of_nonneg_right w (by positivity)
    _ = _ := by rw [show (1+1/8:ℝ)=9/8 by norm_num,mul_comm]

theorem linear_scale (k : ℕ) (T : Finset I) (sizes : Fintype.card I=10*k+2) :
    ((ball T k).card : ℝ) ≤ (9/8)^2 * (8*(9/8)^10)^k := by
  calc
    _ ≤ 8^k * (9/8)^(Fintype.card I) := ball_eighth T k
    _ = _ := by rw [sizes,pow_add,pow_mul,mul_pow]; ring

theorem linear_bound (k : ℕ) (T : Finset I) (sizes : Fintype.card I=10*k+2) :
    ((ball T k).card : ℝ) / 2^(5*k) ≤ 2*(9/10:ℝ)^k := by
  apply (div_le_iff₀ (by positivity : (0:ℝ)<2^(5*k))).mpr
  calc
    _ ≤ (9/8)^2 * (8*(9/8)^10)^k := linear_scale k T sizes
    _ ≤ 2 * ((9/10:ℝ) * 2^5)^k := by
      apply mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) k)
        (by positivity) (by norm_num)
    _ = _ := by rw [mul_pow,pow_mul]; ring

end PhysicalPnp.DetectorPlacement.Neighborhood
