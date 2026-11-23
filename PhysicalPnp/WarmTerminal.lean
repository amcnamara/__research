import PhysicalPnp.GibbsPatterns

/-! A boundary cut limits the relative change in a positive partition sum
under a block flip. Hidden spins and arbitrary common nonnegative weights
are allowed. A matching of separate pairs attains the bound. -/

namespace PhysicalPnp.WarmTerminal

open SignedCut (Network)

variable {V J H : Type*} [Fintype J]

def cutSize (G : Network V J) (side : V → Bool) :=
  (Finset.univ.filter (fun j => SignedCut.crosses G side j = true)).card

theorem flip_cost (G : Network V J) (side x : V → Bool) :
    SignedCut.energy G (SignedCut.flip x side) ≤ SignedCut.energy G x + cutSize G side := by
  simp only [SignedCut.energy, cutSize, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  unfold SignedCut.cost SignedCut.crosses SignedCut.flip IsingSignedPatch.edgeCost HotChain.mismatch
  generalize G.negative j = s
  generalize x (G.left j) = a
  generalize x (G.right j) = b
  generalize side (G.left j) = l
  generalize side (G.right j) = r
  cases s <;> cases a <;> cases b <;> cases l <;> cases r <;> decide

theorem cut_le_contacts [DecidableEq V] (G : Network V J) (A : Finset V) :
    cutSize G (fun v => decide (v ∈ A)) ≤ (GibbsPatterns.incident G A).card := by
  apply Finset.card_le_card
  intro j hj
  have h := (Finset.mem_filter.mp hj).2
  apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  by_contra! outside
  simp [SignedCut.crosses, outside.1, outside.2] at h

theorem cut_le_area [DecidableEq V] (G : Network V J) (A : Finset V) (D : ℕ)
    (degree : ∀ v ∈ A, (GibbsPatterns.neighbors G v).card ≤ D) :
    cutSize G (fun v => decide (v ∈ A)) ≤ A.card * D :=
  (cut_le_contacts G A).trans (GibbsPatterns.incident_bound G A D degree)

variable [Fintype H]

/-- The hidden records may carry further common statistical weights. -/
def weight (G : Network V J) (z : ℚ) (w : H → ℚ) (encode : H → V → Bool) :=
  ∑ h, w h * z^(SignedCut.energy G (encode h))

/-- Changing boundary labels may also relabel hidden states by any bijection
which preserves the common background weight. -/
theorem cut_bound (G : Network V J) {z : ℚ} (pos : 0 ≤ z) (warm : z ≤ 1)
    (w : H → ℚ) (hw : ∀ h, 0 ≤ w h) (a b : H → V → Bool) (side : V → Bool)
    (perm : H ≃ H) (background : ∀ h, w (perm h) = w h)
    (coupled : ∀ h, b (perm h) = SignedCut.flip (a h) side) :
    z^(cutSize G side) * weight G z w a ≤ weight G z w b := by
  unfold weight
  rw [Finset.mul_sum, ← perm.sum_comp (fun h => w h * z^(SignedCut.energy G (b h)))]
  apply Finset.sum_le_sum
  intro h _
  rw [background, coupled, mul_left_comm, ← pow_add]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one pos warm ((flip_cost G side (a h)).trans_eq (Nat.add_comm ..))) (hw h)

/-- At z=3/4 two independent factor-two tolerances permit at most four
missing cut bonds when emulating a bond of integer strength m. -/
theorem factor_two_budget {Z₀ Z₁ A : ℚ} (positive : 0 < A) (c m : ℕ)
    (cut : (3/4 : ℚ)^c * Z₀ ≤ Z₁) (base : A/2 ≤ Z₀)
    (flipped : Z₁ ≤ 2*A*(3/4 : ℚ)^m) : m ≤ c+4 := by
  by_contra! short
  have exponents : c+5 ≤ m := by omega
  have decay := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 3/4)
    (by norm_num : (3/4:ℚ) ≤ 1) exponents
  rw [pow_add] at decay
  have left := mul_le_mul_of_nonneg_left base (by positivity : 0 ≤ (3/4:ℚ)^c)
  have right := mul_le_mul_of_nonneg_left decay (by positivity : 0 ≤ 2*A)
  have h := (left.trans cut).trans (flipped.trans right)
  have hp : 0 < (3/4 : ℚ)^c * A := mul_pos (by positivity) positive
  norm_num at h
  linarith only [h, hp]

theorem exact_budget {z A : ℚ} (pos : 0 < z) (warm : z < 1) (positive : 0 < A) (c m : ℕ)
    (cut : z^c * A ≤ A * z^m) : m ≤ c := by
  by_contra! short
  have strict := pow_lt_pow_right_of_lt_one₀ pos warm short
  linarith only [mul_lt_mul_of_pos_right strict positive, cut]

/-- One independently accessible contact per copy, using separate
degree-one terminals. -/
def matching (m : ℕ) : Network (Fin m × Bool) (Fin m) where
  left i := (i, false)
  right i := (i, true)
  negative _ := false

theorem matching_degree (m : ℕ) (v : Fin m × Bool) :
    (GibbsPatterns.neighbors (matching m) v).card = 1 := by
  obtain ⟨i,b⟩ := v
  have eq : GibbsPatterns.neighbors (matching m) (i,b) = {i} := by
    ext j
    cases b <;> simp [GibbsPatterns.neighbors, matching]
  simp [eq]

theorem matching_attains (m : ℕ) (z : ℚ) :
    cutSize (matching m) Prod.snd = m ∧
      weight (matching m) z (fun _ : Unit => 1) (fun _ _ => false) = 1 ∧
      weight (matching m) z (fun _ : Unit => 1) (fun _ => Prod.snd) = z^m := by
  simp [cutSize, SignedCut.crosses, matching, weight, SignedCut.energy, SignedCut.cost,
    IsingSignedPatch.edgeCost, HotChain.mismatch]

end PhysicalPnp.WarmTerminal
