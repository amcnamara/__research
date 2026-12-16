import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

/-! Counting distinct conflicting rows after failed searches by subcommittees.
The hypothesis on committees comes from the block partition. Only the existence
of a failed majority at a forced row is used. No labels of later dead queries
are required, and each query has its actual public reader vector. -/

namespace PublicMajorityCollision

open Finset

def credit : ℕ → ℕ → ℕ
  | 0, _ => 0
  | g + 1, r => min r (2^(g+1)) + credit g r

theorem small (g r : ℕ) : credit g r + 2 ≤ 2 * 2^g := by
  induction g with
  | zero => simp [credit]
  | succ k ih =>
    simp only [credit, pow_succ]
    omega

theorem monotone {r s : ℕ} (h : s ≤ r) (g : ℕ) : credit g s ≤ credit g r := by
  induction g with
  | zero => exact le_rfl
  | succ k ih => exact Nat.add_le_add (min_le_min_right _ h) ih

theorem decrease (g j s r : ℕ) (hj : j < g) (hr : r ≤ 2^(g-j)) (hs : s ≤ r) :
    credit g s + (r-s)*(j+1) ≤ credit g r := by
  induction j generalizing g with
  | zero =>
    cases g with
    | zero => omega
    | succ k =>
      rw [Nat.sub_zero] at hr
      have := monotone hs k
      simp only [credit, min_eq_left hr, min_eq_left (hs.trans hr), mul_one]
      omega
  | succ j ih =>
    cases g with
    | zero => omega
    | succ k =>
      rw [Nat.succ_sub_succ_eq_sub] at hr
      have hr' : r ≤ 2^(k+1) :=
        hr.trans (Nat.pow_le_pow_right (by decide) (by omega))
      have := ih k (by omega) hr
      simp only [credit, min_eq_left hr', min_eq_left (hs.trans hr'), Nat.mul_succ] at this ⊢
      omega

variable {I Q : Type} [DecidableEq I] [DecidableEq Q]

def errors (q₀ : Q) (read : I → Q → Bool) (label : Q → Bool) (q : Q) (i : I) :
    Prop := (read i q != read i q₀) ≠ label q

open Classical in
theorem cover (g : ℕ) (active : Finset I)
    (bad : Q → I → Prop)
    (challenge : ∀ R : Finset I, R ⊆ active → R.Nonempty →
      ∃ (j : ℕ) (B : Finset I) (q : Q), j < g ∧ R.card ≤ 2^(g-j) ∧ B ⊆ R ∧
      g < 2*B.card*(j+1) ∧ B.card ≤ 2*(B.filter (bad q)).card) :
    ∃ C : Finset Q, g*C.card < 8*2^g ∧ ∀ i ∈ active, ∃ q ∈ C, bad q i := by
  suffices aux : ∀ R : Finset I, R ⊆ active →
      ∃ C : Finset Q, g*C.card ≤ 4*credit g R.card ∧ ∀ i ∈ R, ∃ q ∈ C, bad q i by
    obtain ⟨C, cost, kills⟩ := aux active Subset.rfl
    have := small g active.card
    exact ⟨C, by omega, kills⟩
  intro R
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    intro hR
    by_cases he : R.Nonempty
    · obtain ⟨j, B, q, hj, hr, hB, hs, hv⟩ := challenge R hR he
      let D := B.filter (bad q)
      have hD : D ⊆ R := (filter_subset _ _).trans hB
      have hcard : (R \ D).card + D.card = R.card := card_sdiff_add_card_eq_card hD
      have hpos : 0 < D.card := by
        change B.card ≤ 2 * D.card at hv
        by_contra! hz
        have hb : B.card = 0 := by omega
        simp [hb] at hs
      have hsub : R \ D ⊂ R := ssubset_iff_of_subset (sdiff_subset) |>.mpr (by
        obtain ⟨i, hi⟩ := card_pos.mp hpos
        exact ⟨i, hD hi, fun h => (mem_sdiff.mp h).2 hi⟩)
      obtain ⟨T, cost, kill⟩ := ih (R \ D) hsub (sdiff_subset.trans hR)
      refine ⟨insert q T, ?_, ?_⟩
      · have hgain := decrease g j (R \ D).card R.card hj hr (by omega)
        rw [show R.card - (R \ D).card = D.card by omega] at hgain
        have hh : g < 4 * (D.card*(j+1)) := by
          apply lt_of_lt_of_le hs
          calc
            _ ≤ 2 * (2*D.card) * (j+1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hv)
            _ = _ := by ring
        have hstep := Nat.mul_le_mul_left g (card_insert_le q T)
        rw [Nat.mul_succ] at hstep
        omega
      · intro i hi
        by_cases hid : i ∈ D
        · exact ⟨q, mem_insert_self _ _, (mem_filter.mp hid).2⟩
        obtain ⟨a, ha, h⟩ := kill i (mem_sdiff.mpr ⟨hi, hid⟩)
        exact ⟨a, mem_insert_of_mem ha, h⟩
    · refine ⟨∅, by simp, fun i hi => ?_⟩
      exact (he ⟨i, hi⟩).elim

omit [DecidableEq I] in
theorem opposite (q₀ q₁ : Q) (label : Q → Bool) (read : I → Q → Bool)
    (h₀ : label q₀ = false) (h₁ : label q₁ = true) (C : Finset Q)
    (i : I) (e : ∃ q ∈ C, errors q₀ read label q i) :
    ∃ u ∈ insert q₀ (insert q₁ C), ∃ v ∈ insert q₀ (insert q₁ C),
      label u = false ∧ label v = true ∧ read i u = read i v := by
  obtain ⟨q, hq, h⟩ := e
  have hq' : q ∈ insert q₀ (insert q₁ C) := mem_insert_of_mem (mem_insert_of_mem hq)
  have h₁' : q₁ ∈ insert q₀ (insert q₁ C) := mem_insert_of_mem (mem_insert_self _ _)
  by_cases same : read i q₀ = read i q₁
  · exact ⟨q₀, mem_insert_self _ _, q₁, h₁', h₀, h₁, same⟩
  unfold errors at h
  cases y : label q with
  | false =>
    refine ⟨q, hq', q₁, h₁', y, h₁, ?_⟩
    cases a : read i q₀ <;> cases b : read i q₁ <;> cases c : read i q <;>
      simp_all
  | true =>
    refine ⟨q₀, mem_insert_self _ _, q, hq', h₀, y, ?_⟩
    cases a : read i q₀ <;> cases c : read i q <;> simp_all

#print axioms small
#print axioms decrease
#print axioms cover
#print axioms opposite

end PublicMajorityCollision
