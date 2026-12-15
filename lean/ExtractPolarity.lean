import ExtractChecked

/-! A negative clock control. A stable oracle can answer an arbitrary
function of the public object immediately. The ordered reader cannot
even see the last polarity before reaching that address. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false


namespace Loop.Print
open Schedule Source Circuit Filter Topology

variable {n : ℕ}

open Machine
variable (F : Form (Fin n)) (s : History n) (h : Mask n) (z b : Bit)
variable (C : Code)

theorem before (p q : Bus) (r : Stream) (t : ℕ)
    (same : ∀ d i j k, i<t → p d i j k = q d i j k) :
    C.exec p r t = C.exec q r t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Code.exec,Code.exec,ih (fun d i j k hi => same d i j k (by omega))]
    have hi : (C.exec q r t).i < t+1 := Nat.lt_succ_of_le (C.storage q r t).2.2.1
    simp only [Code.advance,same _ _ _ _ hi]

theorem pin_prefix (i : ℕ) (hi : i < lastPin n) :
    line (question F s h z) i = line (question F s h b) i := by
  simp only [line,question,hi,if_true]
  rfl

theorem serial_prefix (d i j k) (hi : i < lastPin n) :
    serial (question F s h z) d i j k = serial (question F s h b) d i j k := by
  simp only [serial,Machine.restrict,data,trial,pin_prefix F s h z b i hi]
  rfl

theorem early {t : ℕ} (ht : t ≤ lastPin n) (w : Bits t) :
    (reader C).run (question F s h z) t w =
      (reader C).run (question F s h b) t w := by
  simp only [reader,Code.out]
  rw [before C (serial (question F s h z)) (serial (question F s h b))
    (Layout.extend w) t (fun d i j k hi => serial_prefix F s h z b d i j k (hi.trans_le ht))]

theorem initial_blind (p q : Query) (a b : Bits 0) :
    (reader C).run p 0 a = (reader C).run q 0 b := rfl

theorem no_initial_oracle (w : Bits 0) :
    ¬ ∀ a : Bit, (reader C).run (question F s h a) 0 w =
        (immediate Query.polarity).run (question F s h a) 0 w := by
  intro H
  have e := (H 0).symm.trans ((initial_blind C _ (question F s h 1) w w).trans (H 1))
  exact zero_ne_one (Option.some.inj (show some (0:Bit) = some 1 from e))

theorem zero_bias {t : ℕ} (ht : t ≤ lastPin n) :
    (reader C).mean (question F s h) t = 0 := by
  unfold Reader.mean
  rw [expect_comm]
  have row (w : Bits t) :
      (𝔼 z, Reader.raw z ((reader C).run (question F s h z) t w)) = 0 := by
    have eq (z : Bit) := early F s h z 0 C ht w
    simp_rw [eq]
    cases (reader C).run (question F s h 0) t w with
    | none => simp [Reader.raw]
    | some x =>
      simp only [Reader.raw,add_comm x]
      exact (avg_shift x sign).trans Reader.fair
  simp only [row,Fintype.expect_const]

#print axioms no_initial_oracle
#print axioms zero_bias

theorem tick_missed {P : Type} (R : Reader P) (p : P) {t u : ℕ} (ht : t ≤ u)
    (a z : Bit) (w : Bits u) :
    Reader.raw z (R.run p u w) * sign a -
      Reader.raw z (R.run p t (cut ht w)) * sign a ≤ ind (R.run p t (cut ht w) = none) := by
  cases he : R.run p t (cut ht w) with
  | some b => simp [R.stable p ht w b he]
  | none =>
    cases R.run p u w with
    | none => simp
    | some b =>
      simp only [Reader.raw,zero_mul,sub_zero,← sign_add,ind_yes (Eq.refl _)]
      rcases sign_range (b+z+a) with h₁|h₁ <;> rw [h₁] <;> norm_num

variable (E : Tag)

theorem reached {t u : ℕ} (hu : t ≤ u) (ht : t ≤ lastPin n) :
    (reader C).correlation (question F) (E.label n) (bucket (solutions F)) u ≤
      (reader C).unfinished (question F) (E.label n) (bucket (solutions F)) t := by
  unfold Reader.correlation Reader.unfinished score
  apply expect_le_expect
  intro r _
  apply expect_le_expect
  intro a _
  apply mul_le_mul_of_nonneg_left _ (ind_nn _)
  let V := vote (E.label n) (bucket (solutions F) r) a
  suffices h :
      (reader C).mean (question F r a) u * sign V -
      (reader C).mean (question F r a) t * sign V ≤
      𝔼 z, 𝔼 w, ind ((reader C).run (question F r a z) t w = none) by
    rw [zero_bias F r a C ht,zero_mul,sub_zero] at h
    exact h
  unfold Reader.mean
  rw [expect_mul,expect_mul,← expect_sub_distrib]
  apply expect_le_expect
  intro b _
  let p := question F r a b
  rw [← cut_uniform hu (fun w => Reader.raw b ((reader C).run p t w)),
    ← cut_uniform hu (fun w => ind ((reader C).run p t w = none))]
  rw [expect_mul,expect_mul,← expect_sub_distrib]
  exact expect_le_expect fun w _ => tick_missed _ _ hu _ _ _

theorem running_anti : Antitone (running F E C) := by
  intro t u ht
  rw [running_eq,running_eq]
  apply expect_le_expect
  intro r _
  apply expect_le_expect
  intro a _
  apply mul_le_mul_of_nonneg_left _ (ind_nn _)
  apply expect_le_expect
  intro b _
  let p := question F r a b
  rw [← cut_uniform ht (fun w => ind ((reader C).run p t w = none))]
  apply expect_le_expect
  intro w _
  apply ind_mono
  intro hl
  cases he : (reader C).run p t (cut ht w) with
  | none => rfl
  | some b =>
    have hc := (reader C).stable p ht w b he
    rw [hc] at hl
    contradiction

#print axioms reached
#print axioms running_anti

/-- This control is specific to unary input heads. A nonzero forced
correlation requires a corresponding fraction of calls to last through
the read of the polarity. It is not a general query lower bound. -/
theorem polarity_clock {δ B : ℝ} (hp : 0 < weight F E)
    (good : (reader C).Performance (question F) (E.label n) (bucket (solutions F)) δ B) :
    (answer n:ℝ) * δ ≤ B := by
  have h : δ * weight F E ≤ running F E C (lastPin n) := by
    rw [weight_eq,running_eq]
    apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨u,hu,hs⟩ := good.bias (lastPin n) ε he
    exact hs.trans (add_le_add_right (reached F C E hu le_rfl) ε)
  have hw := good.clock (answer n)
  rw [Reader.cost_sum,← weight_eq] at hw
  simp_rw [← running_eq] at hw
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) (le_trans ?_ hw)
  have hsum := sum_le_sum (s := range (answer n)) (f := fun _ => running F E C (lastPin n))
    (g := running F E C) (fun i hi => running_anti F C E
      (Nat.le_of_lt_succ (mem_range.mp hi)))
  simpa only [sum_const,nsmul_eq_mul,card_range] using hsum

#print axioms polarity_clock

theorem public_clock {c : ℕ} {D B : ℕ → ℕ}
    (hg : Guarantees E C c D B) (hn : 3 ≤ n) (hc : c ≤ n) (ho : Ordered F)
    (hx : (solutions F).Nonempty) :
    (answer n:ℝ) * (1/(D n:ℝ)) ≤ B n := by
  have hm := mass_pos E hn F hx
  have h := (exact_law _ _ _ _ _).mp hg _ hn hc F ho hx
  exact polarity_clock F C E (by rw [weight_eq]; exact hm)
    ((Reader.conditional_iff _ _ _ _ hm _ _).mp h)

#print axioms public_clock

end Loop.Print
end
end PublicExtraction
