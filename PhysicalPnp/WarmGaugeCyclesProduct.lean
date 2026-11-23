import PhysicalPnp.WarmCableScale

/-! A signed finite product differs from its constant and linear terms by
at most quadratic order in the sum of absolute perturbations. -/
namespace PhysicalPnp.WarmGaugeCycles

variable {I : Type*}

theorem product_remainder (S : Finset I) (h r : I→ℚ) (cap : ∀e,|h e|≤r e) :
    |(∏e∈S,(1+h e))-1-∑e∈S,h e| ≤ (∑e∈S,r e)^2/2*(∏e∈S,(1+r e)) := by
  classical
  have rpos (e) : 0≤r e := (abs_nonneg _).trans (cap e)
  have all (T : Finset I) : |(∏e∈T,(1+h e))-1|≤(∑e∈T,r e)*(∏e∈T,(1+r e)) ∧
      |(∏e∈T,(1+h e))-1-∑e∈T,h e|≤(∑e∈T,r e)^2/2*(∏e∈T,(1+r e)) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert e T fresh ih =>
      let H := ∏i∈T,(1+h i)
      let P := ∏i∈T,(1+r i)
      let R := ∑i∈T,r i
      let A := ∑i∈T,h i
      have P0 : 0≤P := Finset.prod_nonneg (fun i _=>by linarith only [rpos i])
      have R0 : 0≤R := Finset.sum_nonneg (fun i _=>rpos i)
      have grow : P≤(1+r e)*P := by nlinarith only [mul_nonneg (rpos e) P0]
      have mag : |H|≤P := by
        dsimp only [H,P]
        rw [Finset.abs_prod]
        apply Finset.prod_le_prod (fun _ _=>abs_nonneg _)
        intro i _
        exact (abs_add_le (1:ℚ) (h i)).trans (by simpa only [abs_one] using add_le_add_left (cap i) 1)
      change |H-1|≤R*P ∧ |H-1-A|≤R^2/2*P at ih
      simp only [Finset.prod_insert fresh,Finset.sum_insert fresh]
      change |(1+h e)*H-1|≤(r e+R)*((1+r e)*P) ∧ |(1+h e)*H-1-(h e+A)|≤(r e+R)^2/2*((1+r e)*P)
      constructor
      · calc
          _ = |(H-1)+h e*H| := by ring_nf
          _ ≤ |H-1|+|h e*H| := abs_add_le _ _
          _ ≤ R*P+r e*P := by rw [abs_mul]; exact add_le_add ih.1 (mul_le_mul (cap e) mag (abs_nonneg _) (rpos e))
          _ ≤ _ := by rw [←add_mul,add_comm R]; exact mul_le_mul_of_nonneg_left grow (add_nonneg (rpos e) R0)
      · calc
          _ = |(H-1-A)+h e*(H-1)| := by ring_nf
          _ ≤ |H-1-A|+|h e*(H-1)| := abs_add_le _ _
          _ ≤ R^2/2*P+r e*(R*P) := by rw [abs_mul]; exact add_le_add ih.2 (mul_le_mul (cap e) ih.1 (abs_nonneg _) (rpos e))
          _ ≤ (r e+R)^2/2*P := by nlinarith only [mul_nonneg (sq_nonneg (r e)) P0]
          _ ≤ _ := mul_le_mul_of_nonneg_left grow (by positivity)
  exact (all S).2

theorem product_le_two (S : Finset I) (r : I→ℚ) (pos : ∀i,0≤r i) (small : ∑e∈S,r e≤1/2) :
    (∏e∈S,(1+r e))≤2 := by
  classical
  have unionBound (T : Finset I) : (∏e∈T,(1+r e))-1≤(∑e∈T,r e)*(∏e∈T,(1+r e)) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert e T fresh ih =>
      let P := ∏i∈T,(1+r i)
      let R := ∑i∈T,r i
      have P0 : 0≤P := Finset.prod_nonneg (fun i _=>by linarith only [pos i])
      have R0 : 0≤R := Finset.sum_nonneg (fun i _=>pos i)
      have grow : P≤(1+r e)*P := by nlinarith only [mul_nonneg (pos e) P0]
      change P-1≤R*P at ih
      rw [Finset.prod_insert fresh,Finset.sum_insert fresh]
      change (1+r e)*P-1≤(r e+R)*((1+r e)*P)
      exact (show (1+r e)*P-1≤(r e+R)*P by linarith only [ih]).trans
        (mul_le_mul_of_nonneg_left grow (add_nonneg (pos e) R0))
  have P0 : 0≤∏e∈S,(1+r e) := Finset.prod_nonneg (fun i _=>by linarith only [pos i])
  linarith only [unionBound S,mul_le_mul_of_nonneg_right small P0]

end PhysicalPnp.WarmGaugeCycles
