import ExtractFrequency

/-! Public calls restart on independent tapes. The forced hypothesis uses finite
prefixes of an unbounded computation. Only those prefixes enter the proof.
There is no condition on the other public inputs. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false


variable {P : Type} {t u : ℕ}

structure Reader (P : Type) where
  run : P → (t : ℕ) → Bits t → Option Bit
  stable : ∀ p {t u} (h : t ≤ u) (w : Bits u) b,
    run p t (cut h w) = some b → run p u w = some b

namespace Reader

/-- The exact elapsed clock truncated at the tape length. -/
def ticks (R : Reader P) (p : P) (w : Bits t) : ℝ :=
  ∑ i : Fin t, ind (R.run p i.val (cut i.isLt.le w) = none)

theorem ticks_nn (R : Reader P) (p : P) (w : Bits t) : 0 ≤ R.ticks p w :=
  sum_nonneg fun _ _ => ind_nn _

theorem timeout (R : Reader P) (p : P) (w : Bits t) (hn : R.run p t w = none) :
    R.ticks p w = t := by
  have hh (i : Fin t) : R.run p i.val (cut i.isLt.le w) = none := by
    cases he : R.run p i.val (cut i.isLt.le w) with
    | none => rfl
    | some b => rw [R.stable p i.isLt.le w b he] at hn; contradiction
  simp [ticks,hh]

/-- Signed response after undoing the final polarity. An unfinished run
contributes zero to the finite-horizon correlation. -/
def raw (z : Bit) : Option Bit → ℝ
  | none => 0
  | some b => sign (b+z)

theorem fair : (𝔼 b : Bit, sign b) = 0 := by
  have h := avg_shift (1 : Bit) sign
  simp_rw [sign_add,sign_one,← expect_mul] at h
  linarith

abbrev Coins (t : ℕ) := Bit × Bits t × Bit

def call (R : Reader P) (p : Bit → P) (w : Coins t) : Bit :=
  ((R.run (p w.1) t w.2.1).getD w.2.2) + w.1

def mean (R : Reader P) (p : Bit → P) (t : ℕ) : ℝ :=
  𝔼 z, 𝔼 w, raw z (R.run (p z) t w)

theorem mean_eq (R : Reader P) (p : Bit → P) (t : ℕ) :
    (𝔼 w : Coins t, sign (R.call p w)) = R.mean p t := by
  rw [expect_pair]
  apply expect_congr rfl
  intro z _
  rw [expect_pair]
  apply expect_congr rfl
  intro w _
  change (𝔼 b, sign ((R.run (p z) t w).getD b + z)) = _
  cases R.run (p z) t w with
  | none => exact (avg_shift z sign).trans fair
  | some b => exact Fintype.expect_const _

theorem mean_range (R : Reader P) (p : Bit → P) (t : ℕ) :
    -1 ≤ R.mean p t ∧ R.mean p t ≤ 1 := by
  rw [← mean_eq]
  constructor
  · apply le_expect univ_nonempty
    intro w _
    rcases sign_range (R.call p w) with h|h <;> rw [h]
    norm_num
  · apply expect_le univ_nonempty
    intro w _
    rcases sign_range (R.call p w) with h|h <;> rw [h]
    norm_num

def spent (R : Reader P) (p : Bit → P) (t : ℕ) : ℝ :=
  𝔼 z, 𝔼 w : Bits t, R.ticks (p z) w

theorem later (R : Reader P) (p : Bit → P) (a : Bit) (h : t ≤ u) :
    t * (R.mean p u * sign a - R.mean p t * sign a) ≤ R.spent p t := by
  unfold mean spent
  rw [expect_mul,expect_mul,← expect_sub_distrib,mul_expect]
  apply expect_le_expect
  intro z _
  rw [← cut_uniform h (fun w => raw z (R.run (p z) t w)),
    ← cut_uniform h (fun w => R.ticks (p z) w)]
  rw [expect_mul,expect_mul,← expect_sub_distrib,mul_expect]
  apply expect_le_expect
  intro w _
  cases he : R.run (p z) t (cut h w) with
  | some b =>
    rw [R.stable (p z) h w b he,sub_self,mul_zero]
    exact ticks_nn _ _ _
  | none =>
    rw [timeout _ _ _ he]
    have hs : raw z (R.run (p z) u w) * sign a - raw z none * sign a ≤ 1 := by
      cases R.run (p z) u w with
      | none => simp
      | some b =>
        simp only [raw, zero_mul,sub_zero,← sign_add]
        rcases sign_range (b+z+a) with h₁|h₁ <;> rw [h₁]
        norm_num
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hs

end Reader

variable {J S W : Type} [Fintype J] [DecidableEq J] [Fintype S]

def mass (E : W → Word J) (X : S → Finset W) : ℝ :=
  𝔼 s, 𝔼 h, ind (Forced E (X s) h)

theorem mass_nn (E : W → Word J) (X : S → Finset W) : 0 ≤ mass E X :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => ind_nn _

theorem mass_floor {I : Type} [Fintype I] [DecidableEq I] {q : ℕ}
    (E : Word I → Word J) (X : Finset (Word I)) (hne : X.Nonempty)
    (size : Fintype.card I + 2 ≤ q) (hq : 8 ≤ q) :
    3/(32*q) ≤ mass E (bucket (q := q) X) := by
  apply le_trans (seed_floor X hne size hq)
  apply expect_le_expect
  intro s _
  apply le_expect univ_nonempty
  exact fun h _ => ind_mono (fun hc => singleton_forced E _ hc h)

namespace Reader

def correlation (R : Reader P) (p : S → Word J → Bit → P)
    (E : W → Word J) (X : S → Finset W) (t : ℕ) : ℝ :=
  𝔼 s, score E (X s) (fun h => R.mean (p s h) t)

def cost (R : Reader P) (p : S → Word J → Bit → P)
    (E : W → Word J) (X : S → Finset W) (t : ℕ) : ℝ :=
  𝔼 s, 𝔼 h, ind (Forced E (X s) h) * R.spent (p s h) t

/-- Conditional performance, with the common denominator cleared. The clock
condition bounds every truncation of the expected elapsed time. The correlation
is required along arbitrarily long finite horizons, with arbitrarily small slack. -/
structure Performance (R : Reader P) (p : S → Word J → Bit → P)
    (E : W → Word J) (X : S → Finset W) (δ B : ℝ) : Prop where
  bias : ∀ t : ℕ, ∀ ε : ℝ, 0 < ε → ∃ u ≥ t, δ * mass E X ≤ R.correlation p E X u + ε
  clock : ∀ t, R.cost p E X t ≤ B * mass E X

theorem cap_loss (R : Reader P) (p : S → Word J → Bit → P)
    (E : W → Word J) (X : S → Finset W) (h : t ≤ u) :
    t * (R.correlation p E X u - R.correlation p E X t) ≤ R.cost p E X t := by
  unfold correlation cost score
  rw [← expect_sub_distrib,mul_expect]
  apply expect_le_expect
  intro s _
  rw [← expect_sub_distrib,mul_expect]
  apply expect_le_expect
  intro a _
  rw [← mul_sub,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (R.later _ _ h) (ind_nn _)

theorem capped {R : Reader P} {p : S → Word J → Bit → P}
    {E : W → Word J} {X : S → Finset W} {δ B : ℝ}
    (perf : R.Performance p E X δ B) (ht : 0 < t) (time : 4*B ≤ δ*t) :
    3/4 * δ * mass E X ≤ R.correlation p E X t := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨u,hu,hb⟩ := perf.bias t ε he
  have step := (R.cap_loss p E X hu).trans (perf.clock t)
  have clk := mul_le_mul_of_nonneg_right time (mass_nn E X)
  have ct : R.correlation p E X u - R.correlation p E X t ≤ δ * mass E X / 4 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < t by exact_mod_cast ht)
    linarith
  linarith

#print axioms mass_floor
#print axioms capped
end Reader

end
end PublicExtraction
