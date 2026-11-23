import PhysicalPnp.ProductFieldGibbs
import PhysicalPnp.ProductFieldContact
import PhysicalPnp.MaskedUnitFormula

/-! Sharp maximum terminal degree for preparing an independently biased
assignment of low mean defect on every satisfiable m-clause formula. -/

namespace PhysicalPnp.ProductFieldBudget

open ProductFieldContact (Device sector total contacts population star)
open ProductFieldGibbs (fields)
open LocalReferenceSpin (Formula)
open ClauseProductMean (mean)

def Universal (z : ℚ) (D m : ℕ) (limit : ℚ) := ∀ (n : ℕ) (F : Formula n),
  F.length=m → (∃ a,F.eval a=true) → ∃ control : Fin n→Device,
    (∀ i,contacts (control i).graph≤D ∧ 0<total ((control i).Z z)) ∧
    mean F (fun i=>population ((control i).Z z) true)<limit

private theorem star_field (z : ℚ) (D : ℕ) (w : Fin n→Bool) :
    (fun i => population ((star D (w i)).Z z) true) = fields z D w := by
  funext i
  cases s : w i <;> simp [fields,s,population,ProductFieldContact.star_total,ProductFieldContact.star_sector]

private theorem error (z : ℚ) (pos : 0<z) (D : ℕ) (w : Fin n→Bool) (i : Fin n) :
    ClauseProductEncoding.errorAt (fields z D w) w i = z^D/(1+z^D) := by
  have den : 1+z^D≠0 := by positivity
  cases s : w i <;> simp [ClauseProductEncoding.errorAt,fields,s]
  field_simp

private theorem repeated_yes (m : ℕ) :
    (ProductFieldContact.repeated m true).eval (fun _=>true)=true := by
  induction m <;> simp [ProductFieldContact.repeated,List.replicate_succ,Std.Sat.CNF.eval,Std.Sat.CNF.Clause.eval, *]

/-- One repeated literal is enough for necessity. Separate pinned stars
at each data site suffice on all formulas for sufficiency. -/
theorem universal_iff (z : ℚ) (pos : 0<z) (warm : z≤1) (D m : ℕ) (limit : ℚ) :
    Universal z D m limit ↔ (m:ℚ)*(z^D/(1+z^D))<limit := by
  constructor
  · intro all
    obtain ⟨control,valid,hit⟩ := all 1 (ProductFieldContact.repeated m true)
      (by simp [ProductFieldContact.repeated]) ⟨_,repeated_yes m⟩
    apply (ProductFieldContact.achievable_iff z pos.le warm D m true limit).mp
    refine ⟨control 0,(valid 0).1,(valid 0).2,?_⟩
    have same : (fun i => population ((control i).Z z) true) =
        fun _ : Fin 1 => population ((control 0).Z z) true := by
      funext i
      rw [Subsingleton.elim i 0]
    simpa only [ProductFieldContact.score,←same] using hit
  · rintro target n F len ⟨w,sat⟩
    refine ⟨fun i=>star D (w i),fun i=>⟨(ProductFieldContact.star_contacts D _).le,?_⟩,?_⟩
    · rw [ProductFieldContact.star_total]
      positivity
    · rw [star_field]
      have bound := ClauseProductEncoding.mean_bound F w sat (fields z D w)
        (ProductFieldGibbs.valid z pos D w) _ (fun i => (error z pos D w i).le)
      exact bound.trans_lt (len ▸ target)

theorem positive_margin (D m : ℕ) : Universal (1/2) D m 1 ↔ m≤2^D := by
  rw [universal_iff _ (by norm_num) (by norm_num),←ProductFieldContact.achievable_iff
    (1/2) (by norm_num) (by norm_num) D m true,ProductFieldContact.one_iff]

theorem half_margin (D m : ℕ) : Universal (1/2) D m (1/2) ↔ 2*m≤2^D := by
  rw [universal_iff _ (by norm_num) (by norm_num),←ProductFieldContact.achievable_iff
    (1/2) (by norm_num) (by norm_num) D m true,ProductFieldContact.half_iff]

theorem distinct_mean (m : ℕ) (μ : (Fin m→Bool)→ℚ) :
    ClauseProductEncoding.expected μ (SpectralUnitLower.units m) =
      ∑ i,ClauseProductEncoding.mismatch μ (fun _=>true) i := by
  have count (a : Fin m→Bool) : (EqualityChainCut.violations (SpectralUnitLower.units m) a:ℚ)=
      ∑ i, if a i then (0:ℚ) else 1 := by
    rw [SpectralUnitLower.violations_units]
    exact_mod_cast MaskedUnitFormula.sum_bad m a
  simp only [ClauseProductEncoding.expected,count,Finset.mul_sum,ClauseProductEncoding.mismatch]
  rw [Finset.sum_comm]

/-- With distinct unit clauses, sitewise contact floors also constrain
arbitrarily correlated preparations having the specified one-site marginals. -/
theorem distinct_floor (z : ℚ) (pos : 0≤z) (warm : z≤1) (D m : ℕ) (μ : (Fin m→Bool)→ℚ)
    (control : Fin m→Device) (bounds : ∀ i, contacts (control i).graph≤D ∧ 0<total ((control i).Z z))
    (marginals : ∀ i, ClauseProductEncoding.mismatch μ (fun _=>true) i = population ((control i).Z z) false) :
    (m:ℚ)*(z^D/(1+z^D)) ≤ ClauseProductEncoding.expected μ (SpectralUnitLower.units m) := by
  rw [distinct_mean]
  have single (i : Fin m) := ProductFieldContact.contact_floor (control i).graph D (bounds i).1 z pos warm
    (control i).w (control i).nonnegative (control i).hidden (bounds i).2 true
  calc
    _ = ∑ _ : Fin m,z^D/(1+z^D) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => by rw [marginals]; exact single i

theorem hundred : IsLeast {D | Universal (1/2) D 100 1} 7 ∧
    IsLeast {D | Universal (1/2) D 100 (1/2)} 8 := by
  constructor
  · refine ⟨(positive_margin 7 100).mpr (by decide),?_⟩
    intro d hit
    by_contra! short
    have h := (positive_margin d 100).mp hit
    have le := Nat.pow_le_pow_right (by decide : 0<2) (show d≤6 by omega)
    omega
  · refine ⟨(half_margin 8 100).mpr (by decide),?_⟩
    intro d hit
    by_contra! short
    have h := (half_margin d 100).mp hit
    have le := Nat.pow_le_pow_right (by decide : 0<2) (show d≤7 by omega)
    omega

end PhysicalPnp.ProductFieldBudget
