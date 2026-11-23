import PhysicalPnp.ClauseProductEncodingBits
import PhysicalPnp.ClauseProductMean
import PhysicalPnp.SpectralUnitLower

/-! For every given satisfying word, logarithmic dyadic site precision gives a
positive constant margin in the mean-energy observation. The fields encode
that word. Constructing them from an arbitrary satisfiable input requires
finding a suitable center or otherwise selecting biases that pass the test. -/

namespace PhysicalPnp.ClauseProductEncoding

open Std.Sat
open LocalReferenceSpin (Formula)
open ClauseProductMean (Bounds mass mean)

theorem product_error (p : Fin n→ℚ) (w : Word n) (i : Fin n) :
    mismatch (mass p) w i=errorAt p w i := by
  calc
    _ = missed (mass p) [(i,w i)] := by
      apply Finset.sum_congr rfl
      intro a _
      cases h : a i <;> cases g : w i <;> simp [h,g]
    _ = ClauseProductMean.clause [(i,w i)] p := (ClauseProductMean.clause_eq _ p).symm
    _ = errorAt p w i := by rw [ClauseProductMean.unit]; cases h : w i <;> simp [errorAt,h,ClauseProductMean.bitMass]

theorem mean_bound (F : Formula n) (w : Word n) (sat : F.eval w=true)
    (p : Fin n→ℚ) (law : Bounds p) (ε : ℚ) (calibrated : ∀ i,errorAt p w i≤ε) :
    mean F p≤F.length*ε := by
  rw [ClauseProductMean.mean_eq]
  apply correlated_bound F w sat (mass p) (ClauseProductMean.mass_nonneg p law)
  simpa only [product_error] using calibrated

theorem mean_pass (F : Formula n) (p : Fin n→ℚ) (law : Bounds p) :
    1-mean F p≤passMass (mass p) F := by
  simpa only [ClauseProductMean.mean_eq,expected] using
    pass_ge F (mass p) (ClauseProductMean.mass_nonneg p law) (ClauseProductMean.mass_sum p)

/-- These conclusions concern the actual first moment and the probability
of obtaining a satisfying assignment in one canonical product draw. -/
theorem robust (F : Formula n) (w : Word n) (sat : F.eval w=true)
    (p : Fin n→ℚ) (law : Bounds p) (calibrated : ∀ i,errorAt p w i≤budget F.length) :
    mean F p<1/2 ∧ 1/2<passMass (mass p) F := by
  have first := (mean_bound F w sat p law _ calibrated).trans_lt (total_budget F.length)
  exact ⟨first,by linarith [mean_pass F p law]⟩

theorem field_bounds (m extra : ℕ) (w : Word n) : Bounds (field m extra w) :=
  fun i=>⟨(field_interior m extra w i).1.le,(field_interior m extra w i).2.le⟩

theorem dyadic_margin (F : Formula n) (w : Word n) (sat : F.eval w=true) (extra : ℕ := 0) :
    mean F (field F.length extra w)<1/2 ∧
      1/2<passMass (mass (field F.length extra w)) F := by
  apply robust F w sat _ (field_bounds F.length extra w)
  intro i
  rw [field_error]
  exact (quantum_lt_budget F.length extra).le

theorem near_field_bounds (m : ℕ) (w : Word n) (p : Fin n→ℚ)
    (close : ∀ i,|p i-field m 1 w i|≤quantum m 1) : Bounds p := by
  have h := twice_quantum m 0
  have two : 2<(denominator m 0:ℚ) := by exact_mod_cast denominator_two m 0
  have small : quantum m 0<1/2 := one_div_lt_one_div_of_lt (by norm_num) two
  intro i
  obtain ⟨lo,hi⟩ := abs_le.mp (close i)
  cases hbit : w i <;> simp [field_eq,hbit] at lo hi <;> constructor <;> linarith

/-- A full least-significant step of arbitrary perturbation per site still
certifies positive score when the encoder uses one guard bit. -/
theorem perturbed_margin (F : Formula n) (w : Word n) (sat : F.eval w=true)
    (p : Fin n→ℚ) (close : ∀ i,|p i-field F.length 1 w i|≤quantum F.length 1) :
    mean F p<1/2 ∧ 1/2<passMass (mass p) F :=
  robust F w sat p (near_field_bounds F.length w p close) (fun i=>(one_step _ w p close i).le)

theorem model_of_positive (F : Formula n) (p : Fin n→ℚ) (law : Bounds p) (score : 0<1-mean F p) :
    ∃ a,F.eval a=true := by
  by_contra! none
  have zero : passMass (mass p) F=0 := by simp [passMass,none]
  linarith [mean_pass F p law]

/-- Quantifying over all encoded centers describes exactly satisfiability,
including at zero sites or zero clauses. -/
theorem dyadic_iff (F : Formula n) :
    (∃ w,F.eval w=true) ↔ ∃ center,mean F (field F.length 0 center)<1/2 := by
  constructor
  · rintro ⟨w,h⟩
    exact ⟨w,(dyadic_margin F w h).1⟩
  · rintro ⟨v,h⟩
    exact model_of_positive F _ (field_bounds F.length 0 v) (by linarith)

/-- Independent positive unit clauses on distinct coordinates attain the
mean bound exactly at every common site-error probability. -/
theorem unit_mean (m : ℕ) (ε : ℚ) :
    mean (SpectralUnitLower.units m) (fun _=>1-ε)=(m:ℚ)*ε := by
  simp [mean,SpectralUnitLower.units,List.map_ofFn,List.sum_ofFn,Function.comp_def,
    ClauseProductMean.unit,ClauseProductMean.bitMass]

theorem unit_margin_iff (m : ℕ) (nonempty : 0<m) (ε : ℚ) :
    mean (SpectralUnitLower.units m) (fun _=>1-ε)<1/2 ↔ ε<1/(2*(m:ℚ)) := by
  rw [unit_mean,lt_div_iff₀ (show 0<2*(m:ℚ) by positivity)]
  constructor <;> intro h <;> nlinarith

theorem units_sum (m : ℕ) (p : Fin m→ℚ) :
    mean (SpectralUnitLower.units m) p=∑ i, (1-p i) := by
  simp [mean,SpectralUnitLower.units,List.map_ofFn,List.sum_ofFn,Function.comp_def,
    ClauseProductMean.unit,ClauseProductMean.bitMass]

/-- Every strict upper-endpoint dyadic bias on a common k-bit grid misses the
positive bit with probability at least 2⁻ᵏ. On the unit family this gives an
exact necessary and sufficient denominator even if all biases may differ. -/
theorem unit_grid_iff (m k : ℕ) :
    (∃ c : Fin m→Fin (2^k),
      mean (SpectralUnitLower.units m) (fun i=>(c i).val/(2:ℚ)^k)<1/2) ↔ 2*m<2^k := by
  have Dpos : (0:ℚ)<(2:ℚ)^k := by positivity
  constructor
  · rintro ⟨c,margin⟩
    have each (i : Fin m) : 1/(2:ℚ)^k≤1-(c i).val/(2:ℚ)^k := by
      have lo : (c i).val+1≤(2:ℕ)^k := (c i).isLt
      have q : ((c i).val:ℚ)+1≤(2:ℚ)^k := by exact_mod_cast lo
      apply (div_le_iff₀ Dpos).mpr
      field_simp
      linarith
    have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>each i)
    rw [units_sum] at margin
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
    have prod : (m:ℚ)/(2:ℚ)^k<1/2 := by simpa only [mul_one_div] using sum.trans_lt margin
    have h := (div_lt_div_iff₀ Dpos (by norm_num : (0:ℚ)<2)).mp prod
    exact_mod_cast (show 2*(m:ℚ)<(2:ℚ)^k by linarith)
  · intro size
    let top : Fin (2^k) := ⟨2^k-1,Nat.sub_lt (by positivity) (by decide)⟩
    refine ⟨fun _=>top,?_⟩
    have v : ((top.val:ℕ):ℚ)/(2:ℚ)^k=1-1/(2:ℚ)^k := by
      change ((2^k-1:ℕ):ℚ)/(2:ℚ)^k=_
      rw [Nat.cast_sub (Nat.succ_le_of_lt (by positivity)),Nat.cast_pow]
      field_simp
    simp_rw [v]
    rw [unit_mean,mul_one_div,div_lt_div_iff₀ Dpos (by norm_num : (0:ℚ)<2)]
    have bound : 2*(m:ℚ)<(2:ℚ)^k := by exact_mod_cast size
    linarith

end PhysicalPnp.ClauseProductEncoding
