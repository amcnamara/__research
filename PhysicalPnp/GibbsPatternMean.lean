import PhysicalPnp.GibbsDefectCounts
import PhysicalPnp.IsingPatchDefectCosts

/-! The lower bound for one conditional pattern gives a lower bound on the
mean number of defects and on the mean excess physical energy. -/

namespace PhysicalPnp.GibbsPatternMean

open GibbsPatterns
open scoped Classical
noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]

def numerator (E : Spins V → ℕ) (z : ℝ) (event : Spins V → Prop) (f : Spins V → ℝ) : ℝ :=
  ∑ x, if event x then f x * z^(E x) else 0

def mean (E : Spins V → ℕ) (z : ℝ) (event : Spins V → Prop) (f : Spins V → ℝ) : ℝ :=
  numerator E z event f / mass E z event

theorem count_numerator (E : Spins V → ℕ) (z : ℝ) (P : I → Pattern V) (old : Spins V → Prop) :
    numerator E z old (fun x => (GibbsDefectCounts.defects P x).card) =
      ∑ i, mass E z (fun x => old x ∧ (P i).occurs x) := by
  classical
  simp only [numerator,mass]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : old x
  · simp only [h,if_true,true_and]
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul]
    rfl
  · simp [h]

/-- No pairwise disjointness is required for a first-moment lower bound. -/
theorem count (E : Spins V → ℕ) {z : ℝ} (positive : 0<z) (cold : z≤1)
    (P : I → Pattern V) (s B : ℕ) (small : ∀ i, (P i).sites.card≤s)
    (cost : ∀ i x, E ((P i).overwrite x) ≤ E x+B) (old : Spins V → Prop)
    (preserve : ∀ i x, old x → old ((P i).overwrite x)) (live : 0<mass E z old) :
    (Fintype.card I:ℝ)*(z^B/2^s) ≤ mean E z old (fun x => (GibbsDefectCounts.defects P x).card) := by
  apply (le_div_iff₀ live).mpr
  rw [count_numerator]
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    conditional_occurrence E positive cold (P i) s B (small i) (cost i) old (preserve i))
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc] using sum

theorem energy_of_count (E : Spins V → ℕ) {z : ℝ} (positive : 0<z)
    (P : I → Pattern V) (old : Spins V → Prop) (live : 0<mass E z old) (low gap : ℕ)
    (wall : ∀ x, old x → low+gap*(GibbsDefectCounts.defects P x).card ≤ E x) :
    (low:ℝ)+(gap:ℝ)*mean E z old (fun x => (GibbsDefectCounts.defects P x).card) ≤
      mean E z old (fun x => E x) := by
  let D : Spins V → ℝ := fun x => (GibbsDefectCounts.defects P x).card
  change (low:ℝ) + (gap:ℝ)*(numerator E z old D / mass E z old) ≤ numerator E z old (fun x => E x) / mass E z old
  apply (le_div_iff₀ live).mpr
  have algebra (a b w : ℝ) (h : 0<w) : (a + b / w) * w = a*w+b := by field_simp
  rw [← mul_div_assoc,algebra _ _ _ live]
  simp only [numerator,mass,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases h : old x
  · have hw : (low:ℝ) + (gap:ℝ) * D x ≤ E x := by dsimp [D]; exact_mod_cast wall x h
    simpa only [if_pos h,add_mul,mul_assoc] using mul_le_mul_of_nonneg_right hw (pow_nonneg positive.le (E x))
  · simp [h]

/-- Every positive-mass condition preserved by overwriting the five interior
sites has extensive mean excess energy on the actual two-track verifier. -/
theorem verifier_energy (F : LocalReferenceSpin.Formula d) {z : ℝ} (positive : 0<z) (cold : z≤1)
    (old : IsingTwoTrackVerifier.State F → Prop)
    (preserve : ∀ i x, old x → old ((ofEmbedding (IsingPatchDefects.block (IsingTwoTrackVerifier.order F) i)
      IsingPatchDefects.pattern).overwrite x)) (live : 0<mass (IsingTwoTrackVerifier.energy F) z old) :
    (IsingTwoTrackVerifier.floor F:ℝ) + 4*((IsingTwoTrackVerifier.order F:ℝ)^3 * (z^16/32)) ≤
      mean (IsingTwoTrackVerifier.energy F) z old (fun x => IsingTwoTrackVerifier.energy F x) := by
  let N := IsingTwoTrackVerifier.order F
  let P (i : Fin (IsingPatchDefects.Count N)) := ofEmbedding (IsingPatchDefects.block N i) IsingPatchDefects.pattern
  let E := IsingTwoTrackVerifier.energy F
  have bound := count E positive cold P 5 16 (fun _ => by simp [P,ofEmbedding])
    (fun i x => IsingPatchDefects.overwrite_le (IsingListPatch.cableSign (IsingTwoTrackVerifier.source F)) i _ x)
    old preserve live
  have eq (x : IsingTwoTrackVerifier.State F) : GibbsDefectCounts.defects P x = IsingPatchDefects.defects x := by
    ext i
    simp [GibbsDefectCounts.defects,IsingPatchDefects.defects,P,occurs_embedding,N]
  have energyBound := energy_of_count E positive P old live (IsingTwoTrackVerifier.floor F) 4
    (fun x _ => by simpa only [eq] using IsingPatchDefects.counted_floor F x)
  apply le_trans _ energyBound
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [IsingPatchDefects.block_count,Nat.cast_pow,show (2:ℝ)^5=32 by norm_num] using bound

end

end PhysicalPnp.GibbsPatternMean
