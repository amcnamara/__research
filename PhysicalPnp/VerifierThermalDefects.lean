import PhysicalPnp.GibbsDefectCounts
import PhysicalPnp.GibbsSingleSpin
import PhysicalPnp.IsingPatchDefectCosts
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

private theorem overwrite_cost (F : Formula d) (i : Fin (Count (order F))) (x : State F) :
    energy F ((cross (order F) i).overwrite x) ≤ energy F x+16 :=
  IsingPatchDefects.overwrite_le (IsingListPatch.cableSign (IsingTwoTrackVerifier.source F)) i pattern x

theorem equilibrium (F : Formula d) {z : ℝ} (positive : 0<z) (cold : z≤1) :
    probability (energy F) z (Better F) ≤ (1-z^16/32)^((order F)^3) :=
  equilibrium_of_cost F positive cold 16 (overwrite_cost F)

private theorem count_eq (N : ℕ) (x : IsingPatchLayout.State N) :
    GibbsDefectCounts.defects (cross N) x = IsingPatchDefects.defects x := by
  classical
  ext i
  simp only [GibbsDefectCounts.defects,IsingPatchDefects.defects,Finset.mem_filter,
    Finset.mem_univ,true_and,cross,GibbsPatterns.occurs_embedding]

/-- A larger energy tolerance allows more isolated centers, at a factor of
at most two in the probability bound for each extra tolerated center. -/
theorem energy_tail (F : Formula d) {z : ℝ} (positive : 0<z) (cold : z≤1) (h : ℕ) :
    probability (energy F) z (fun x => energy F x < floor F+4*(h+1)) ≤
      2^h * (1-z^16/64)^((order F)^3) := by
  apply le_trans _ (count_of_cost F positive cold 16 (overwrite_cost F) h)
  apply div_le_div_of_nonneg_right _ (GibbsPatterns.total_pos (energy F) positive).le
  apply GibbsPatterns.mass_mono (energy F) positive.le
  intro x low
  have bound := IsingPatchDefects.counted_floor F x
  rw [count_eq]
  omega

def boundaryRecord (x : IsingPatchLayout.State N) (p : Fin N) (r : IsingPatchLayout.Side N) :=
  x (IsingImprovementRadius.boundary p r)

private theorem boundary_unchanged (i : Fin (Count N)) (x : IsingPatchLayout.State N) :
    boundaryRecord ((cross N i).overwrite x) = boundaryRecord x := by
  funext p r
  apply if_neg
  intro mem
  obtain ⟨j,_,eq⟩ := Finset.mem_map.mp mem
  exact IsingPatchDefects.block_ne_boundary N i j p r eq

/-- Even specifying every majority-boundary bit, or conditioning on a property
of those bits, leaves the same exponential suppression of the exact energy test. -/
theorem conditional_boundary (F : Formula d) {z : ℝ} (positive : 0<z) (cold : z≤1)
    (select : (Fin (order F) → IsingPatchLayout.Side (order F) → Bool) → Prop)
    (live : 0<mass (energy F) z (fun x => select (boundaryRecord x))) :
    mass (energy F) z (fun x => select (boundaryRecord x) ∧ Better F x) /
      mass (energy F) z (fun x => select (boundaryRecord x)) ≤ (1-z^16/32)^((order F)^3) := by
  let P := cross (order F)
  let old := fun x : State F => select (boundaryRecord x)
  have kept (i) (x : State F) (h : old x) : old ((P i).overwrite x) := by
    change select (boundaryRecord ((cross (order F) i).overwrite x))
    rwa [boundary_unchanged]
  have bound := GibbsPatterns.restricted_avoid_mass (energy F) positive cold P 5 16
    (fun _ _ d => GibbsPatterns.embed_disjoint (block _) (fun _ => pattern) (IsingPatchDefects.disjoint _) d)
    (fun _ => by simp [P,cross,ofEmbedding]) (overwrite_cost F) old kept Finset.univ
  apply (div_le_iff₀ live).mpr
  apply le_trans _ (by simpa only [Finset.card_univ,IsingPatchDefects.block_count,show (2:ℝ)^5=32 by norm_num] using bound)
  apply GibbsPatterns.mass_mono (energy F) positive.le
  rintro x ⟨obs,bet⟩
  exact ⟨obs,fun i _ occurs => excludes F x bet i ((GibbsPatterns.occurs_embedding _ _ _).mp occurs)⟩

theorem time_required (F : Formula d) {z : ℝ} (positive : 0<z) (cold : z≤1)
    (K : GibbsBarrier.Kernel (State F)) (inv : GibbsBarrier.Subinvariant K (fun x => z^(energy F x))) (t : ℕ)
    (success : 2/3 ≤ equilibriumHit F z K t) :
    (2/3)*Real.exp ((order F:ℝ)^3*(z^16/32)) ≤ (t+1 : ℝ) :=
  time_required_of_cost F positive cold 16 (overwrite_cost F) K inv t success

private theorem control_exponent {n a : ℕ} (size : 4*(n+1)≤a) :
    ((n:ℝ)+1)^3/32768 ≤ (a:ℝ)^3*((1/2:ℝ)^16/32) := by
  have realSize : 4*((n:ℝ)+1)≤(a:ℝ) := by exact_mod_cast size
  have pos : 0≤4*((n:ℝ)+1) := by positivity
  have cube := pow_le_pow_left₀ pos realSize 3
  norm_num at cube ⊢
  linarith only [cube]

/-- On raw words of length n+1 an ordinary machine already knows the answer
in one transition. At z=1/2 the routed exact-energy readout has an exponential
observation requirement even if initialized at equilibrium. -/
theorem one_step_control (n t : ℕ) (K : GibbsBarrier.Kernel (State (FirstSymbolControl.formula true n)))
    (inv : GibbsBarrier.Subinvariant K (fun x => (1/2:ℝ)^(energy (FirstSymbolControl.formula true n) x))) :
    let F := FirstSymbolControl.formula true n
    (∃ x, Better F x) ∧ (2/3 ≤ equilibriumHit F (1/2) K t →
      (2/3)*Real.exp (((n:ℝ)+1)^3/32768) ≤ (t+1 : ℝ)) := by
  dsimp only
  let F := FirstSymbolControl.formula true n
  have accepts := (IsingImprovement.cut_iff_certificate _ _ _ _ (FirstSymbolControl.total _ _)).mpr
    ⟨IsingImprovementRadius.yesCertificate n⟩
  obtain ⟨a,cost⟩ := (IsingImprovement.cut_iff_floor F).mp accepts
  refine ⟨⟨a,?_⟩,?_⟩
  · change energy F a < energy F (IsingImprovement.reference F)
    rw [cost,IsingImprovement.reference_energy]
    omega
  · intro success
    have time := time_required F (z := 1/2) (by norm_num) (by norm_num) K inv t success
    have size := IsingImprovementRadius.witness_order FirstSymbolControl.verifier
      (FirstSymbolControl.input true n) (n+1) 1
    change 4*(n+1)≤order F at size
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (control_exponent size)) (by norm_num)).trans time

end

end PhysicalPnp.VerifierThermalDefects
