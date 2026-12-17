import Mathlib

namespace OneBallForTheFirstFailedGate
open Finset
open scoped symmDiff

variable {I : Type} [DecidableEq I]

lemma translate (s t : Finset I) (hs : s ∈ t.powerset) (z : ℝ) :
    ∑ u ∈ t.powerset, z ^ (s ∆ u).card = (1 + z) ^ t.card := by
  have h : ∀ u ∈ t.powerset, s ∆ u ∈ t.powerset := by
    intro u hu
    rw [mem_powerset] at hs hu ⊢
    intro i hi
    rcases mem_symmDiff.mp hi with a | b
    · exact hs a.1
    · exact hu b.1
  calc
    _ = ∑ u ∈ t.powerset, z ^ u.card := by
      apply sum_bij' (fun u _ => s ∆ u) (fun u _ => s ∆ u)
      · exact h
      · exact h
      · exact fun _ _ => symmDiff_symmDiff_cancel_left ..
      · exact fun _ _ => symmDiff_symmDiff_cancel_left ..
      · intros; rfl
    _ = _ := by simpa using (prod_one_add (f := fun _ : I => z) t).symm

/-- Rank triangle on the affine cube of selected independent products.
The offset may include all the other quadratic checks. -/
theorem squareEstimate (s : Finset I) (r : Finset I → ℕ) (b : ℝ)
    (hb : 0 ≤ b) (hu : b ≤ 1)
    (sep : ∀ u ∈ s.powerset, ∀ v ∈ s.powerset,
        2 * (u ∆ v).card ≤ r u + r v) :
    (∑ u ∈ s.powerset, b ^ r u) ^ 2 ≤ 2 ^ s.card * (1+b^2) ^ s.card := by
  calc
    _ = ∑ u ∈ s.powerset, ∑ v ∈ s.powerset, b ^ (r u + r v) := by
      simp_rw [sq, sum_mul, mul_sum, pow_add]
    _ ≤ ∑ u ∈ s.powerset, ∑ v ∈ s.powerset, (b^2) ^ (u ∆ v).card := by
      refine sum_le_sum fun u hu' => sum_le_sum fun v hv => ?_
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hb hu (sep u hu' v hv)
    _ = ∑ _u ∈ s.powerset, (1+b^2) ^ s.card :=
      sum_congr rfl (fun u hu' => translate u s hu' _)
    _ = _ := by simp

/-- A verified conjunction can be used as a multiplier on a square
without introducing one coefficient for each of its tests. -/
theorem restrictedSquare {Ω : Type} (L : (Ω → ℝ) → ℝ) (f : Ω → ℝ)
    (A : Ω → ℝ) (hA : ∀ x, A x = 0 ∨ A x = 1)
    (e : ℝ) (h : -e ≤ L (fun x => (A x * f x)^2)) :
    -e ≤ L (fun x => A x * (f x)^2) := by
  convert h using 2
  funext x
  rcases hA x with hx | hx <;> simp [hx]

/-- Members of a translated shortest generator cube with rank at most
half the cutoff have pairwise Hamming distance at most one. -/
theorem twoSmall (S : Finset (Finset I))
    (close : ∀ x ∈ S, ∀ y ∈ S, (x ∆ y).card ≤ 1) :
    S.card ≤ 2 := by
  by_cases h : S.card ≤ 1
  · omega
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (by omega : 1 < S.card)
  have single (w : Finset I) (hw : w ∈ S) (hne : x ≠ w) : ∃ i, x ∆ w = ({i} : Finset I) := by
    apply card_eq_one.mp
    have bound := close x hx w hw
    have nz : (x ∆ w).card ≠ 0 := by
      intro bad
      apply hne
      apply symmDiff_eq_bot.mp
      exact card_eq_zero.mp bad
    omega
  obtain ⟨i,hi⟩ := single y hy hxy
  refine le_trans (card_le_card (t := {x,y}) ?_) card_le_two
  intro z hz
  simp only [mem_insert, mem_singleton]
  by_cases hxz : x = z
  · exact Or.inl hxz.symm
  right
  obtain ⟨j,hj⟩ := single z hz hxz
  have eq : y ∆ z = ({i} : Finset I) ∆ {j} := by
    rw [← hi, ← hj, ← symmDiff_assoc, symmDiff_symmDiff_self']
  have hij : i = j := by
    by_contra ne
    have bound := card_le_one.mp (close y hy z hz)
    apply ne
    rw [eq] at bound
    exact bound i (by simp [mem_symmDiff, ne]) j (by simp [mem_symmDiff, Ne.symm ne])
  rw [← hij] at hj
  have hz' := congrArg (fun t => x ∆ t) (hj.trans hi.symm)
  simpa using hz'

#print axioms twoSmall
#print axioms translate
#print axioms squareEstimate
#print axioms restrictedSquare
end OneBallForTheFirstFailedGate
