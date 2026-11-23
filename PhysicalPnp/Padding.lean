import PhysicalPnp.Precision
import Std.Sat.CNF.Relabel
import Mathlib.Data.Fin.Tuple.Basic

/-! Forced-variable padding preserves SAT witnesses and changes uniform readout rates. -/

namespace PhysicalPnp.Padding

open Std.Sat
open PhysicalPnp.Precision

/-- Preserve the original variable indices and append one positive unit clause
on each new variable. -/
def pad {n : ℕ} (f : CNF (Fin n)) (k : ℕ) : CNF (Fin (n + k)) :=
  f.relabel (Fin.castAdd k) ++ (allTrueCNF k).relabel (Fin.natAdd n)

theorem models_pad_iff {n : ℕ} (f : CNF (Fin n)) (k : ℕ) (b : Fin (n + k) → Bool) :
    (pad f k).eval b = true ↔ f.eval (b ∘ Fin.castAdd k) = true ∧
      b ∘ Fin.natAdd n = fun _ : Fin k => true := by
  simp [pad, allTrueCNF_models]

abbrev Models {n : ℕ} (f : CNF (Fin n)) := {a : Fin n → Bool // f.eval a = true}

/-- A model extends uniquely with k true bits. The inverse drops those bits. -/
def modelsEquiv {n : ℕ} (f : CNF (Fin n)) (k : ℕ) : Models f ≃ Models (pad f k) where
  toFun a := ⟨Fin.append a.val (fun _ : Fin k => true), (models_pad_iff _ _ _).mpr
    ⟨by simpa [Function.comp_def] using a.property, by funext i; simp⟩⟩
  invFun b := ⟨b.val ∘ Fin.castAdd k, ((models_pad_iff _ _ _).mp b.property).1⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    exact Fin.append_left a.val (fun _ : Fin k => true) i
  right_inv b := by
    apply Subtype.ext
    change Fin.append (b.val ∘ Fin.castAdd k) (fun _ : Fin k => true) = b.val
    rw [← ((models_pad_iff _ _ _).mp b.property).2]
    exact Fin.append_castAdd_natAdd

theorem pad_sat_iff {n : ℕ} (f : CNF (Fin n)) (k : ℕ) :
    (∃ b, (pad f k).eval b = true) ↔ ∃ a, f.eval a = true := by
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨_, ((models_pad_iff _ _ _).mp hb).1⟩
  · rintro ⟨a, ha⟩
    exact ⟨_, (modelsEquiv f k ⟨a, ha⟩).property⟩

/-- Literal occurrences count with multiplicity in an explicit formula. -/
def literalCount {α : Type*} (f : CNF α) : ℕ := (f.map List.length).sum

private theorem literalCount_relabel {α β : Type*} (f : CNF α) (r : α → β) :
    literalCount (f.relabel r) = literalCount f := by
  simp [literalCount, CNF.relabel, CNF.Clause.relabel, List.map_map, Function.comp_def]

/-- These are counts of records. An index in a binary encoding still needs
enough bits to name one of n+k variables. -/
theorem pad_size {n : ℕ} (f : CNF (Fin n)) (k : ℕ) :
    (pad f k).length = f.length + k ∧ literalCount (pad f k) = literalCount f + k := by
  have happ {α : Type} (a b : CNF α) : literalCount (a ++ b) = literalCount a + literalCount b := by
    simp [literalCount]
  constructor
  · simp [pad, CNF.relabel, allTrueCNF]
  · rw [pad, happ, literalCount_relabel, literalCount_relabel]
    simp [literalCount, allTrueCNF, List.map_ofFn, List.ofFn_const, Function.comp_def]

/-- Each original model contributes exactly one padded model. Uniform sampling
enlarges the denominator by a factor of 2^k. -/
theorem satRate_pad {n : ℕ} (f : CNF (Fin n)) (k : ℕ) :
    satRate (pad f k) = satRate f / (2 : ℝ) ^ k := by
  have hc := Fintype.card_congr (modelsEquiv f k)
  simp only [Models, Fintype.card_subtype] at hc
  simp only [satRate, ← hc, pow_add, div_div]

/-- Distinguishing the padded instance from a zero-rate control with error
1/3 costs at least 2^k/(2p) independent trials when the original rate is p>0. -/
theorem padded_shot_bound {n t : ℕ} (f : CNF (Fin n)) (k : ℕ) (test : ShotTest t)
    (hno : test.accept 0 ≤ 1 / 3) (hyes : 2 / 3 ≤ test.accept (satRate (pad f k))) :
    (2 : ℝ) ^ k ≤ 2 * (t : ℝ) * satRate f := by
  have h := test.shots_times_rate (satRate_mem _) hno hyes
  rw [satRate_pad, ← mul_div_assoc, le_div_iff₀ (by positivity)] at h
  linarith only [h]

end PhysicalPnp.Padding
