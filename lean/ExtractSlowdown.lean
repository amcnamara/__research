import ExtractForecast

/-! Polynomial slowdown of unbounded expected-time code need not preserve
the mean clock. Simulate only an original capped tape and its fair fallback.
Reordering those finite coins and ignoring unused suffixes is harmless. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false


namespace Reader

variable {P : Type} (R : Reader P) (p : P) {t k : ℕ}

theorem after (done : ∀ w, R.run p k w ≠ none) (h : k ≤ t) (w : Bits t) :
    R.run p t w = R.run p k (cut h w) := by
  cases he : R.run p k (cut h w) with
  | none => exact (done _ he).elim
  | some b => exact R.stable p h w b he

theorem paid (done : ∀ w, R.run p k w ≠ none) (w : Bits t) :
    R.ticks p w ≤ k := by
  let S := univ.filter (fun i : Fin t => i.val < k)
  have hS : S.card ≤ k := by
    rw [← card_range k]
    exact card_le_card_of_injOn Fin.val
      (fun _ h => mem_range.mpr (mem_filter.mp h).2)
      (fun _ _ _ _ h => Fin.ext h)
  unfold ticks
  rw [← sum_subset (subset_univ S) (fun i _ hi => ?_)]
  · apply le_trans (sum_le_sum fun _ _ => ind_le _)
    simpa using (show (S.card : ℝ) ≤ k by exact_mod_cast hS)
  · have hi' : k ≤ i.val := by
      by_contra! he
      exact hi (mem_filter.mpr ⟨mem_univ _,he⟩)
    rw [R.after p done hi']
    exact ind_no (done _)

theorem late_mean (done : ∀ w, R.run p k w ≠ none) (h : k ≤ t) (z : Bit) :
    (𝔼 w : Bits t, raw z (R.run p t w)) = 𝔼 w : Bits k, raw z (R.run p k w) := by
  simp_rw [R.after p done h]
  exact cut_uniform h (fun w => raw z (R.run p k w))

theorem with_fair (z : Bit) (a : Option Bit) :
    (𝔼 b : Bit, raw z (some (a.getD b))) = raw z a := by
  cases a with
  | some b => exact Fintype.expect_const _
  | none => exact (avg_shift z sign).trans fair

#print axioms paid

end Reader

namespace Loop.Print
open Schedule Source Circuit

/-- A finite tape simulation. A fresh bit breaks a timeout and any spare
coins may go unused. Neither forced masses nor sets of survivors occur
in this local specification. All setup belongs to the simulating clock. -/
def ModelsCap (C : Machine.Code) (R : Reader Query) (e : ℕ) (W : ℕ → ℕ) :=
  ∀ p : Query, Ordered p.formula →
    ∃ a : ℕ, ∃ tape : Bits (W p.N) ≃ Bits (steps e p.N) × Bit × Bits a,
      ∀ w, (reader C).run p (W p.N) w =
        some ((R.run p (steps e p.N) (tape w).1).getD (tape w).2.1)

variable {C : Machine.Code} {R : Reader Query} {e : ℕ} {W : ℕ → ℕ}
variable (sim : ModelsCap C R e W)
include sim

theorem paid_call (p : Query) (ho : Ordered p.formula) :
    ∀ w, (reader C).run p (W p.N) w ≠ none := by
  obtain ⟨a,tape,h⟩ := sim p ho
  intro w
  rw [h]
  simp

theorem mean_call (p : Query) (ho : Ordered p.formula) {t : ℕ} (ht : W p.N ≤ t) (z : Bit) :
    (𝔼 w, Reader.raw z ((reader C).run p t w)) =
      𝔼 w, Reader.raw z (R.run p (steps e p.N) w) := by
  rw [Reader.late_mean _ _ (paid_call sim p ho) ht]
  obtain ⟨a,tape,h⟩ := sim p ho
  let f (u : Bits (steps e p.N) × Bit × Bits a) :=
    Reader.raw z (some ((R.run p (steps e p.N) u.1).getD u.2.1))
  rw [Fintype.expect_equiv tape _ f (fun w => by rw [h]),expect_pair]
  apply expect_congr rfl
  intro w _
  rw [expect_pair]
  simp only [f,Fintype.expect_const,Reader.with_fair]

#print axioms mean_call

theorem translated_bias {E : Tag} {c : ℕ} (hb : Bias R E c e) :
    Ordinary (reader C) E c (fun n => 2 * price e n) W := by
  intro n hn hc F ho hx
  apply (Reader.conditional_iff _ _ _ _ (mass_pos E hn F hx) _ _).mpr
  constructor
  · intro t ε he
    let u := max t (W n)
    refine ⟨u,le_max_left _ _,?_⟩
    have harm := Reader.capped (hb n hn hc _ ho hx) (steps_pos _ _) (time_spec _ _)
    have eq (s : History n) (h : Mask n) :
        (reader C).mean (question F s h) u = R.mean (question F s h) (steps e n) :=
      expect_congr rfl fun z _ => mean_call sim (question F s h z) ho (le_max_right _ _) z
    unfold Reader.correlation at harm ⊢
    simp_rw [eq]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (mass_nn _ _)) (harm.trans (le_add_of_nonneg_right he.le))
    have hp : (0:ℝ) < price e n := by exact_mod_cast price_pos e n
    rw [Nat.cast_mul,Nat.cast_ofNat,margin]
    rw [show 1/(2*(price e n:ℝ)) = (1/2)*(1/(price e n:ℝ)) by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · intro t
    rw [mul_comm,mass,expect_mul]
    apply expect_le_expect
    intro s _
    rw [expect_mul]
    apply expect_le_expect
    intro h _
    apply mul_le_mul_of_nonneg_left _ (ind_nn _)
    exact expect_le univ_nonempty fun z _ => expect_le univ_nonempty
      fun w _ => Reader.paid _ _ (paid_call sim (question F s h z) ho) w

theorem after_translation (c : ℕ) (hw : Poly W) :
    ∃ T : SearchCode, ∃ d, Uniform T d ∧ Safe T ∧ ∀ E : Tag, Bias R E c e → Complete T := by
  have hp : Poly (price e) := ⟨e,fun _ => le_rfl⟩
  obtain ⟨T,d,ht,hs,h⟩ := verifiedSearch C c (fun n => 2 * price e n) W
    (fun _ _ _ => Nat.mul_pos (by decide) (price_pos _ _)) ((Poly.const 2).mul hp) hw
  exact ⟨T,d,ht,hs,fun E hb => h E (translated_bias sim hb)⟩

#print axioms translated_bias
#print axioms after_translation

end Loop.Print
end
end PublicExtraction
