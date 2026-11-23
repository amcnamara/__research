import PhysicalPnp.GroundReadoutAdaptiveAccounting
import PhysicalPnp.GroundReadoutBatchCounting
import PhysicalPnp.GroundReadoutGateSensitivity

/-! An adaptive reader may choose each joint apparatus using the entire
transcript. Bounded error still requires a linear expected number of
readings on uniform critical legal words, averaged also over its random seed. -/

namespace PhysicalPnp.GroundReadoutGateAdaptiveRandom

open GroundReadoutTernaryCube (TernaryWord full members)
open GroundReadoutGateSoundLower (Row criticalWord accepted)
open GroundReadoutGateCorruption (fault badAccepted)
open GroundReadoutGateSensitivity (changed)
open GroundReadoutAdaptiveAccounting (changes steps)
open GroundReadoutGateTwoSided (Guarantees)

def verdict (t : GroundReadoutGateAdaptiveExact.Tree b) (x : Row b) : Prop := t.run x = true

private theorem pair_count (sign : Fin b → Bool) (R : Row b → Prop) :
    (accepted sign R).card*b ≤ (badAccepted sign R).card + (changed sign R).card := by
  classical
  have cover : accepted sign R ×ˢ (Finset.univ : Finset (Fin b)) ⊆ badAccepted sign R ∪ changed sign R := by
    rintro ⟨w,i⟩ h
    have honest := (GroundReadoutGateSoundLower.mem_accepted ..).mp (Finset.mem_product.mp h).1
    by_cases corrupt : R (fault sign w i)
    · exact Finset.mem_union_left _ ((GroundReadoutGateCorruption.mem_badAccepted ..).mpr corrupt)
    · exact Finset.mem_union_right _ ((GroundReadoutGateSensitivity.mem_changed ..).mpr
        (fun same => corrupt (same.mp honest)))
  simpa only [Finset.card_product, Finset.card_univ, Fintype.card_fin] using
    (Finset.card_le_card cover).trans (Finset.card_union_le ..)

private theorem changed_sum (sign : Fin b → Bool) (t : GroundReadoutGateAdaptiveExact.Tree b) :
    (changed sign (verdict t)).card = ∑ w : TernaryWord b, (changes sign t w Finset.univ).card := by
  classical
  simp only [changed, changes, Finset.card_filter, Fintype.sum_prod_type, verdict]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro i _
  have logical (a d : Bool) : (¬(a=true ↔ d=true)) ↔ a≠d := by cases a <;> cases d <;> decide
  simp only [logical]

theorem detections (sign : Fin b → Bool) (t : GroundReadoutGateAdaptiveExact.Tree b) :
    (changed sign (verdict t)).card ≤ 18 * ∑ w : TernaryWord b, steps sign t w := by
  classical
  have counted := GroundReadoutAdaptiveAccounting.adaptive sign
    (fun R cl c => GroundReadoutGateResolution.resolve sign R cl c) t (full b)
  have whole : members (full b) = Finset.univ := by ext; simp
  rw [whole] at counted
  rw [changed_sum]
  exact counted

/-- Expected actual transcript length on the uniform distribution of critical
legal words and the public seed. The sampled decision tree may stop early. -/
noncomputable def mean [Fintype I] (mass : I → ℚ) (trees : I → GroundReadoutGateAdaptiveExact.Tree b) (sign : Fin b → Bool) : ℚ :=
  (∑ i, mass i * (∑ w : TernaryWord b, steps sign (trees i) w : ℕ)) / (3:ℚ)^b

theorem expected [Fintype I] (mass : I → ℚ) (nonneg : ∀ i, 0 ≤ mass i)
    (trees : I → GroundReadoutGateAdaptiveExact.Tree b) (sign : Fin b → Bool) (α β : ℚ)
    (guarantee : Guarantees mass (fun i => verdict (trees i)) sign α β) :
    (b : ℚ) * (1-α-β) ≤ 18 * mean mass trees sign := by
  let cost (i : I) := 18 * ∑ w : TernaryWord b, steps sign (trees i) w
  have localBudget (i : I) := (pair_count sign (verdict (trees i))).trans
    (Nat.add_le_add_left (detections sign (trees i)) _)
  have averaged := GroundReadoutBatchCounting.averaged_cost mass nonneg _ sign cost localBudget α β guarantee
  have lin : (∑ i, mass i*(cost i:ℚ)) =
      18 * ∑ i, mass i*(∑ w : TernaryWord b, steps sign (trees i) w : ℕ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [cost,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [lin] at averaged
  rw [mean, ←mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  simpa only [mul_comm ((3:ℚ)^b)] using averaged

theorem two_thirds [Fintype I] (mass : I → ℚ) (nonneg : ∀ i, 0 ≤ mass i)
    (trees : I → GroundReadoutGateAdaptiveExact.Tree b) (sign : Fin b → Bool)
    (guarantee : Guarantees mass (fun i => verdict (trees i)) sign (1/3) (1/3)) :
    (b : ℚ) ≤ 54 * mean mass trees sign := by
  linarith only [expected mass nonneg trees sign (1/3) (1/3) guarantee]

theorem mean_le_depth [Fintype I] (mass : I → ℚ) (nonneg : ∀ i, 0 ≤ mass i)
    (unit : ∑ i, mass i = 1) (trees : I → GroundReadoutGateAdaptiveExact.Tree b) (sign : Fin b → Bool)
    (k : ℕ) (limit : ∀ i, (trees i).depth ≤ k) : mean mass trees sign ≤ k := by
  have each (i : I) : ∑ w : TernaryWord b, steps sign (trees i) w ≤ 3^b*k := calc
    _ ≤ ∑ _ : TernaryWord b, k := Finset.sum_le_sum fun w _ =>
      ((trees i).transcript_length (criticalWord sign w)).trans (limit i)
    _ = _ := by simp [GroundReadoutTernaryCube.TernaryWord]
  apply (div_le_iff₀ (by positivity : (0:ℚ)<3^b)).mpr
  calc
    _ ≤ ∑ i, mass i * ((3:ℚ)^b*k) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by exact_mod_cast each i) (nonneg i)
    _ = _ := by rw [←Finset.sum_mul,unit,one_mul,mul_comm]

theorem depth_two_thirds [Fintype I] (mass : I → ℚ) (nonneg : ∀ i, 0 ≤ mass i)
    (unit : ∑ i, mass i = 1) (trees : I → GroundReadoutGateAdaptiveExact.Tree b)
    (sign : Fin b → Bool) (k : ℕ) (limit : ∀ i, (trees i).depth ≤ k)
    (guarantee : Guarantees mass (fun i => verdict (trees i)) sign (1/3) (1/3)) :
    b ≤ 54*k := by
  have success := two_thirds mass nonneg trees sign guarantee
  have cost := mean_le_depth mass nonneg unit trees sign k limit
  exact_mod_cast (show (b : ℚ) ≤ 54*k by linarith only [success, cost])

theorem at_5400 [Fintype I] (mass : I → ℚ) (nonneg : ∀ i, 0 ≤ mass i)
    (trees : I → GroundReadoutGateAdaptiveExact.Tree 5400) (sign : Fin 5400 → Bool)
    (guarantee : Guarantees mass (fun i => verdict (trees i)) sign (1/3) (1/3)) :
    100 ≤ mean mass trees sign := by
  have bound := two_thirds mass nonneg trees sign guarantee
  norm_num only [Nat.cast_ofNat] at bound
  linarith only [bound]

end PhysicalPnp.GroundReadoutGateAdaptiveRandom
