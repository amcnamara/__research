import PhysicalPnp.GibbsDefectCounts
import PhysicalPnp.GibbsSingleSpin
import PhysicalPnp.IsingPatchDefects
import PhysicalPnp.IsingImprovementRadius

/-! Exact energy readout on the bounded-degree two-track verifier at a fixed
positive temperature. Cubically many disjoint local patterns obstruct a low
energy sample. Repeated visits from equilibrium need no independence assumption. -/

namespace PhysicalPnp.VerifierThermalDefects

open LocalReferenceSpin (Formula)
open IsingTwoTrackVerifier (State energy floor order)
open IsingPatchDefects (Count block pattern)
open GibbsPatterns (probability mass ofEmbedding)

noncomputable section

abbrev Better (F : Formula d) (x : State F) := energy F x < energy F (IsingImprovement.reference F)

def cross (N : ℕ) (i : Fin (Count N)) := ofEmbedding (block N i) pattern

private theorem excludes (F : Formula d) (x : State F) (improves : Better F x) (i : Fin (Count (order F))) :
    ¬∀ j, x (block (order F) i j) = pattern j :=
  fun realized => IsingPatchDefects.not_improving F x i realized improves

/-- Here B charges an overwrite of a five-site cross in the actual physical energy. -/
theorem equilibrium_of_cost (F : Formula d) {z : ℝ} (positive : 0<z) (cold : z≤1) (B : ℕ)
    (cost : ∀ i x, energy F ((cross (order F) i).overwrite x) ≤ energy F x+B) :
    probability (energy F) z (Better F) ≤ (1-z^B/32)^((order F)^3) := by
  have h := GibbsPatterns.avoid_embeddings (energy F) positive cold (block (order F)) (fun _ => pattern)
    (IsingPatchDefects.disjoint _) B cost (Better F) (excludes F)
  simpa only [IsingPatchDefects.block_count,show (2:ℝ)^5=32 by norm_num] using h

theorem count_of_cost (F : Formula d) {z : ℝ} (positive : 0<z) (cold : z≤1) (B : ℕ)
    (cost : ∀ i x, energy F ((cross (order F) i).overwrite x) ≤ energy F x+B) (h : ℕ) :
    probability (energy F) z (fun x => (GibbsDefectCounts.defects (cross (order F)) x).card ≤ h) ≤
      2^h * (1-z^B/64)^((order F)^3) := by
  let P := cross (order F)
  have bound (U : Finset (Fin (Count (order F)))) := GibbsPatterns.avoid_mass (energy F) positive cold P 5 B
    (fun _ _ d => GibbsPatterns.embed_disjoint (block _) (fun _ => pattern) (IsingPatchDefects.disjoint _) d)
    (fun _ => by simp [P,cross,ofEmbedding]) cost U
  have tail := GibbsDefectCounts.few (energy F) positive P _ bound h
  rw [IsingPatchDefects.block_count] at tail
  convert tail using 3
  ring

/-- The initial random spin configuration has the normalized Gibbs law. -/
def equilibriumHit (F : Formula d) (z : ℝ) (K : GibbsBarrier.Kernel (State F)) (t : ℕ) : ℝ :=
  GibbsBarrier.mass (fun x => z^(energy F x)) (GibbsBarrier.hit K (Better F) t) /
    mass (energy F) z (fun _ => True)

private theorem mark_mass (F : Formula d) (z : ℝ) :
    GibbsBarrier.mass (fun x => z^(energy F x)) (GibbsBarrier.mark (Better F)) =
      mass (energy F) z (Better F) := by
  classical
  apply Finset.sum_congr rfl
  intro x _
  by_cases yes : Better F x <;> simp [GibbsBarrier.mark,yes]

theorem hit_le_probability (F : Formula d) {z : ℝ} (positive : 0<z)
    (K : GibbsBarrier.Kernel (State F)) (inv : GibbsBarrier.Subinvariant K (fun x => z^(energy F x))) (t : ℕ) :
    equilibriumHit F z K t ≤ (t+1 : ℝ) * probability (energy F) z (Better F) := by
  have hit := GibbsDefectCounts.stationary_hit K _ (fun x => (pow_pos positive (energy F x)).le) inv (Better F) t
  rw [mark_mass] at hit
  simpa only [equilibriumHit,probability,mul_div_assoc] using
    div_le_div_of_nonneg_right hit (GibbsPatterns.total_pos (energy F) positive).le

private theorem power_le_exp (n : ℕ) {c : ℝ} (c_le : c≤1) :
    (1-c)^n ≤ Real.exp (-(n:ℝ)*c) := by
  have h : 1-c≤Real.exp (-c) := by linarith only [Real.add_one_le_exp (-c)]
  have bound := pow_le_pow_left₀ (sub_nonneg.mpr c_le) h n
  simpa only [← Real.exp_nat_mul,mul_neg,neg_mul] using bound

theorem time_required_of_cost (F : Formula d) {z : ℝ} (positive : 0<z) (cold : z≤1) (B : ℕ)
    (cost : ∀ i x, energy F ((cross (order F) i).overwrite x) ≤ energy F x+B)
    (K : GibbsBarrier.Kernel (State F)) (inv : GibbsBarrier.Subinvariant K (fun x => z^(energy F x))) (t : ℕ)
    (success : 2/3 ≤ equilibriumHit F z K t) :
    (2/3)*Real.exp (((order F:ℝ)^3)*(z^B/32)) ≤ (t+1 : ℝ) := by
  let c : ℝ := z^B/32
  have cap : c≤1 := by
    have h := pow_le_one₀ positive.le cold (n := B)
    dsimp only [c]
    linarith
  have bound := (equilibrium_of_cost F positive cold B cost).trans (power_le_exp ((order F)^3) cap)
  have hit := success.trans ((hit_le_probability F positive K inv t).trans
    (mul_le_mul_of_nonneg_left bound (by positivity)))
  push_cast at hit
  rw [neg_mul,Real.exp_neg] at hit
  apply (le_div_iff₀ (Real.exp_pos _)).mp
  simpa only [div_eq_mul_inv,c] using hit

end

end PhysicalPnp.VerifierThermalDefects
