import PhysicalPnp.GroundReadoutGateSensitivity
import PhysicalPnp.GroundReadoutBatchCounting

/-! A fixed bank of joint binary-readout apparatuses may feed all its answers
to arbitrary Boolean postprocessing. Even with public random selection of
the entire bank and decoder, bounded worst-input error costs linearly many
readings in the number of independent visible gate occurrences. -/

namespace PhysicalPnp.GroundReadoutGateMany

open GroundReadoutGateSoundLower (Row Closed accepted criticalWord)
open GroundReadoutGateCorruption (fault badAccepted)
open GroundReadoutGateSensitivity (changed mem_changed changed_card_absolute)
open GroundReadoutGateTwoSided (Guarantees)

noncomputable def bits (test : Fin k → Row b → Prop) (x : Row b) : Fin k → Bool := by
  classical exact fun j => decide (test j x)

def verdict (test : Fin k → Row b → Prop) (decode : (Fin k → Bool) → Bool) (x : Row b) : Prop :=
  decode (bits test x) = true

/-- Pair an accepted legal critical word with every single fault position.
If the final answer changes, at least one of the chosen readings changes. -/
theorem count (sign : Fin b → Bool) (test : Fin k → Row b → Prop)
    (closed : ∀ j, Closed (test j)) (decode : (Fin k → Bool) → Bool) :
    (accepted sign (verdict test decode)).card * b ≤
      (badAccepted sign (verdict test decode)).card + 3^b * (4*k) := by
  classical
  let union := Finset.univ.biUnion fun j => changed sign (test j)
  have unionSize : union.card ≤ 3^b * (4*k) := calc
    _ ≤ Finset.univ.card * (4*3^b) :=
      Finset.card_biUnion_le_card_mul _ _ _ fun j _ => changed_card_absolute sign _ (closed j)
    _ = _ := by simp; ring
  have cover : (accepted sign (verdict test decode)) ×ˢ (Finset.univ : Finset (Fin b)) ⊆
      badAccepted sign (verdict test decode) ∪ union := by
    rintro ⟨w,i⟩ h
    have yes := (GroundReadoutGateSoundLower.mem_accepted ..).mp (Finset.mem_product.mp h).1
    by_cases pass : verdict test decode (fault sign w i)
    · exact Finset.mem_union_left _ ((GroundReadoutGateCorruption.mem_badAccepted ..).mpr pass)
    · apply Finset.mem_union_right
      by_contra none
      have same : bits test (criticalWord sign w) = bits test (fault sign w i) := by
        funext j
        have outside : (w,i) ∉ changed sign (test j) := fun mem =>
          none (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,mem⟩)
        have eq : test j (criticalWord sign w) ↔ test j (fault sign w i) :=
          Classical.not_not.mp (fun different => outside ((mem_changed ..).mpr different))
        simp only [bits, propext eq]
      apply pass
      simpa only [verdict, ←same] using yes
  have bound := (Finset.card_le_card cover).trans (Finset.card_union_le ..)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at bound
  omega

/-- `α` and `β` bound false rejection and false acceptance on every
visible row. All apparatuses and the external decoder may share randomness. -/
theorem tradeoff [Fintype I] (mass : I → ℚ) (nonneg : ∀ i, 0 ≤ mass i)
    (unit : ∑ i, mass i = 1) (test : I → Fin k → Row b → Prop)
    (closed : ∀ i j, Closed (test i j)) (decode : I → (Fin k → Bool) → Bool)
    (sign : Fin b → Bool) (α β : ℚ)
    (guarantee : Guarantees mass (fun i => verdict (test i) (decode i)) sign α β) :
    (b : ℚ)*(1-α-β) ≤ 4*k := by
  exact_mod_cast GroundReadoutBatchCounting.averaged mass nonneg unit _ sign (4*k)
    (fun i => count sign (test i) (closed i) (decode i)) α β guarantee

theorem two_thirds [Fintype I] (mass : I → ℚ) (nonneg : ∀ i, 0 ≤ mass i)
    (unit : ∑ i, mass i = 1) (test : I → Fin k → Row b → Prop)
    (closed : ∀ i j, Closed (test i j)) (decode : I → (Fin k → Bool) → Bool)
    (sign : Fin b → Bool)
    (guarantee : Guarantees mass (fun i => verdict (test i) (decode i)) sign (1/3) (1/3)) :
    b ≤ 12*k := by
  have le := tradeoff mass nonneg unit test closed decode sign _ _ guarantee
  exact_mod_cast (show (b : ℚ) ≤ 12*k by linarith only [le])

end PhysicalPnp.GroundReadoutGateMany
