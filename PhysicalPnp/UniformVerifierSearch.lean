import PhysicalPnp.BoundaryScan
import PhysicalPnp.GibbsRandomDefects
import PhysicalPnp.UniformCouponScale
import Mathlib.Analysis.SpecificLimits.Normed

/-! Fixed-temperature uniform random-scan heat bath on the original unpadded
two-track verifier. Early selector crossings and late local defects bound the
first time at which any improving configuration is observed. -/

namespace PhysicalPnp.UniformVerifierSearch

open LocalReferenceSpin (Formula)
open IsingTwoTrackVerifier (order State)
open IsingPatchLayout (Spin)
open VerifierScheduledDefects (Better)
open UniformCouponScale (horizon window)
open Filter Topology

noncomputable section

def scan (F : Formula d) := GibbsRandomDefects.kernel F (BoundaryScan.uniform (Spin (order F)))

/-- Starts at the public inactive reference and includes every observation up to t. -/
def success (F : Formula d) (t : ℕ) := GibbsBarrier.hit (scan F) (Better F) t (IsingImprovement.reference F)

def miss : ℝ := 1-(1/(17*321:ℝ))^5

private theorem miss_range : 0≤miss ∧ miss<1 := by norm_num [miss]

/-- S is the whole physical spin count. The initial cutoff 5⌊S/160⌋ is only
a proof device; the actual scan has a single fixed law for every step. -/
theorem first_hit (F : Formula d) (t : ℕ) :
    success F t ≤ 1/(2:ℝ)^(order F) + (t:ℝ)*miss^((order F)^3) := by
  let S := Fintype.card (Spin (order F))
  let law := BoundaryScan.uniform (Spin (order F))
  have sites : 320≤S := UniformCouponScale.verifier_sites F
  have early (k) (small : k≤horizon S) : success F k ≤ 1/(2:ℝ)^(order F) :=
    BoundaryScan.uniform_early F k (z:=1/2) (by norm_num)
      ((Nat.mul_le_mul_left 32 small).trans (UniformCouponScale.small_window S))
  by_cases before : t≤horizon S
  · exact (early t before).trans (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg miss_range.1 _)))
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge before)
    have sr : (1:ℝ)≤S := by exact_mod_cast (by omega : 1≤S)
    have pos : (0:ℝ)<S := by linarith
    have bound := GibbsRandomDefects.late_hit F law (q:=1/(S:ℝ)) (by positivity)
      ((div_le_one pos).mpr sr) (fun _ => le_rfl) (window S) u (IsingImprovement.reference F)
    have late := UniformCouponScale.late_factor S (order F) sites
    change GibbsRandomDefects.bound (order F) (1/(S:ℝ)) (window S) ≤ miss^((order F)^3) at late
    apply bound.trans
    apply add_le_add (early (horizon S) le_rfl)
    apply (mul_le_mul_of_nonneg_left late (Nat.cast_nonneg u)).trans
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg miss_range.1 _)
    exact_mod_cast Nat.le_add_left u (horizon S)

theorem time_required (F : Formula d) (t : ℕ) (works : 2/3≤success F t) :
    (1/2:ℝ)*Real.exp ((order F:ℝ)^3/(17*321:ℝ)^5) ≤ (t:ℝ)+1 := by
  apply UniformCouponScale.time_required (UniformCouponScale.verifier_order F)
  apply (works.trans (first_hit F t)).trans
  apply add_le_add_left _ _
  exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg miss_range.1 _)

theorem raw (V : Machine) (x : Word) (w clock t : ℕ) (total : Thermal.TotalAt V x w clock) :
    let F := ParsimoniousCNF.verifierCNF V x w clock
    ((∃ a, Better F a) ↔ Thermal.Accepts V x w clock) ∧
      success F t ≤ 1/(2:ℝ)^(order F) + t*miss^((order F)^3) := by
  dsimp only
  let F := ParsimoniousCNF.verifierCNF V x w clock
  exact ⟨(SignedCut.improves_iff (IsingImprovement.graph F) (IsingImprovement.reference F)).symm.trans
    (IsingImprovement.cut_iff_accepts V x w clock total),first_hit F t⟩

private theorem polynomial_geometric (p : Polynomial ℕ) {a : ℝ} (pos : 0≤a) (small : a<1) :
    Tendsto (fun n : ℕ => ((p.eval n : ℕ):ℝ)*a^n) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | monomial k c =>
    have lim := (tendsto_pow_const_mul_const_pow_of_lt_one k pos small).const_mul (c:ℝ)
    simpa only [Polynomial.eval_monomial,Nat.cast_mul,Nat.cast_pow,mul_assoc,mul_zero] using lim
  | add p q hp hq => simpa only [Polynomial.eval_add,Nat.cast_add,add_mul,add_zero] using hp.add hq

/-- On every family with patch order at least n, the first-hit probability
vanishes for every polynomial number of updates as n tends to infinity. -/
theorem polynomial_limit {d : ℕ → ℕ} (family : (n : ℕ) → Formula (d n))
    (size : ∀ n, n≤order (family n)) (p : Polynomial ℕ) :
    Tendsto (fun n => success (family n) (p.eval n)) atTop (𝓝 0) := by
  have shrink : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have lim := shrink.add (polynomial_geometric p miss_range.1 miss_range.2)
  apply squeeze_zero (fun n => (GibbsBarrier.hit_mem _ _ _ _).1) _ (by simpa using lim)
  intro n
  let N := order (family n)
  have growth : n≤N^3 := (size n).trans (Nat.le_self_pow (by decide : 3≠0) N)
  apply (first_hit _ _).trans
  apply add_le_add _ (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one miss_range.1 miss_range.2.le growth) (Nat.cast_nonneg _))
  have decline := pow_le_pow_of_le_one (a := (1/2:ℝ)) (by norm_num) (by norm_num) (size n)
  simpa only [one_div,inv_pow] using decline

theorem one_step_limit (p : Polynomial ℕ) :
    Tendsto (fun n => success (FirstSymbolControl.formula true n) (p.eval (n+1))) atTop (𝓝 0) := by
  let size (n : ℕ) : n≤order (FirstSymbolControl.formula true n) := by
    have bound := IsingImprovementRadius.witness_order FirstSymbolControl.verifier (FirstSymbolControl.input true n) (n+1) 1
    change 4*(n+1)≤order (FirstSymbolControl.formula true n) at bound
    omega
  have clock (n : ℕ) : (p.comp (Polynomial.X+1)).eval n=p.eval (n+1) := by simp
  exact (polynomial_limit (FirstSymbolControl.formula true) size (p.comp (Polynomial.X+1))).congr
    (fun n => congrArg (success (FirstSymbolControl.formula true n)) (clock n))

end
end PhysicalPnp.UniformVerifierSearch
