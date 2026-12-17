import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith

open Set

namespace RepairingAllTheAddressTestsInOneTable
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Y : Type} [Fintype Y] [Nonempty Y]


/-- One correction simultaneously repairs all positive directions.
The maximum is over the genuine full column alphabet. -/
theorem obstruction {C : Set V} (conv : Convex ℝ C) (cl : IsClosed C)
    (zero : 0 ∈ C) (scale : ∀ c ∈ C, ∀ n : ℕ, n • c ∈ C)
    (q : Y → V) (pos : ∀ y, q y ∈ C) (d : Y → ℝ) (δ : ℝ)
    (no : ¬ ∃ x ∈ convexHull ℝ (range q), (∑ y, d y • q y) + δ • x ∈ C) :
    ∃ f : V →L[ℝ] ℝ, (∀ x ∈ C, 0 ≤ f x) ∧ (∀ y, f (q y) ≤ 1) ∧
      (∑ y, d y * f (q y)) < -δ := by
  classical
  let M := ∑ y, d y • q y
  let g : V → V := fun x => M + δ • x
  let s := convexHull ℝ (range q)
  have cv : Convex ℝ (g '' s) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨_, convex_convexHull ℝ (range q) hx hy ha hb hab, ?_⟩
    dsimp only [g]
    rw [smul_add, smul_add, smul_add, smul_comm δ a, smul_comm δ b]
    calc
      _ = (a+b) • M + (a • δ • x + b • δ • y) := by rw [hab, one_smul]
      _ = _ := by rw [add_smul]; abel
  have cpt : IsCompact (g '' s) :=
    (Set.finite_range q).isCompact_convexHull.image
      (continuous_const.add (continuous_const.smul continuous_id))
  have disj : Disjoint (g '' s) C := by
    rw [disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ h
    exact no ⟨x,hx,h⟩
  obtain ⟨f,u,v,lo,uv,hi⟩ :=
    geometric_hahn_banach_compact_closed cv cpt conv cl disj
  have fn : ∀ x ∈ C, 0 ≤ f x := by
    intro x hx
    by_contra! h
    obtain ⟨n,hn⟩ := Archimedean.arch (-v) (neg_pos.mpr h)
    rw [smul_neg,neg_le_neg_iff] at hn
    have r := hi _ (scale x hx n)
    rw [map_nsmul] at r
    exact (not_lt_of_ge hn) r
  have neg (y : Y) : (∑ j, d j * f (q j)) + δ * f (q y) < 0 := by
    have h := lo _ (mem_image_of_mem g (show q y ∈ s from
      subset_convexHull ℝ _ (mem_range_self y)))
    have t := hi _ zero
    rw [map_zero] at t
    have r := lt_trans h (lt_trans uv t)
    simpa only [g,M,map_add,map_sum,map_smul,smul_eq_mul] using r
  obtain ⟨y,_,maxi⟩ := Finset.exists_max_image Finset.univ
    (fun j => f (q j)) Finset.univ_nonempty
  have b (j : Y) : f (q j) ≤ f (q y) := maxi j (Finset.mem_univ _)
  have t : 0 < f (q y) := by
    by_contra! e
    have h (j : Y) := le_antisymm ((b j).trans e) (fn _ (pos j))
    simpa [h] using neg y
  refine ⟨(f (q y))⁻¹ • f, ?_, ?_, ?_⟩
  · intro x hx
    exact mul_nonneg (inv_nonneg.mpr t.le) (fn x hx)
  · intro j
    exact (inv_mul_le_iff₀ t).mpr (by rw [mul_one]; exact b j)
  · simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
    simp_rw [mul_left_comm _ (f (q y))⁻¹, ← Finset.mul_sum]
    rw [inv_mul_lt_iff₀ t]
    linarith [neg y]

variable {S : Type} [Fintype S]

/-- Simultaneous repair on almost every placement from the
signed comparison against a common lift. The premise here is in
unnormalized units in the placements. -/
theorem fraction {C : Set V} (conv : Convex ℝ C) (cl : IsClosed C)
    (zero : 0 ∈ C) (scale : ∀ c ∈ C, ∀ n : ℕ, n • c ∈ C)
    (q : Y → V) (pos : ∀ y, q y ∈ C) (d : S → Y → ℝ) (δ err : ℝ)
    (bound : ∀ f : S → V →L[ℝ] ℝ,
      (∀ s x, x ∈ C → 0 ≤ f s x) → (∀ s y, f s (q y) ≤ 1) →
      -err ≤ ∑ s, ∑ y, d s y * f s (q y))
    (bad : Finset S)
    (no : ∀ s ∈ bad, ¬ ∃ x ∈ convexHull ℝ (range q),
      (∑ y, d s y • q y) + δ • x ∈ C) :
    bad.card * δ ≤ err := by
  classical
  have step (s : S) : ∃ f : V →L[ℝ] ℝ, (∀ x ∈ C, 0 ≤ f x) ∧
      (∀ y, f (q y) ≤ 1) ∧
      (∑ y, d s y * f (q y)) ≤ if s ∈ bad then -δ else 0 := by
    by_cases e : s ∈ bad
    · obtain ⟨f,h,a,b⟩ := obstruction conv cl zero scale q pos _ _ (no _ e)
      exact ⟨f,h,a,by rw [if_pos e]; exact b.le⟩
    · exact ⟨0,by simp,by simp,by simp [e]⟩
  choose f hf ht h using step
  have t := (bound f hf ht).trans
    (Finset.sum_le_sum (s := Finset.univ) (fun s _ => h s))
  rw [← Finset.sum_filter] at t
  have e : Finset.univ.filter (fun s => s ∈ bad) = bad := by ext; simp
  rw [e, Finset.sum_const, nsmul_eq_mul, mul_neg, neg_le_neg_iff] at t
  exact t

#print axioms obstruction
#print axioms fraction
end RepairingAllTheAddressTestsInOneTable
