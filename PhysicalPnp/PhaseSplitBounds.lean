import PhysicalPnp.PhaseCompression
import PhysicalPnp.PhaseSplit
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Arithmetic lower bounds on accepted splits of concrete sparse phases. -/

namespace PhysicalPnp.PhaseSplitBounds

open scoped BigOperators
open QuadraticPhase PhaseCompression

theorem tagged_decomposes {k n} (p : PhaseSplit.Phase k n) (ok : PhaseSplit.Covered p) :
    Decomposes (k + n) k (CubicEncoding.gap p) := by
  let piece (a : Bits k) : Piece := ⟨n, fromTerms (PhaseSplit.active a p ok).value, 1⟩
  refine ⟨Finset.univ.toList.map piece, ?_, ?_⟩
  · intro y hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
    change k + n ≤ n + k
    omega
  · calc
      _ = ∑ a : Bits k, QuadraticPhase.gap (fromTerms (PhaseSplit.active a p ok).value) := by
        simp [List.map_map, piece, Piece.mass, Function.comp_def, Finset.sum_map_toList]
      _ = ∑ a : Bits k, (PhaseSplit.leaf p ok a).value := by simp only [PhaseSplit.leaf_gap]
      _ = (PhaseSplit.run p ok).value := (PhaseSplit.branches_value _ _).symm
      _ = _ := PhaseSplit.run_correct _ _

/-- Acceptance by the executable checker certifies an exact sum of quadratic gaps
of the remaining dimension, even when the caller used a permutation of the input names. -/
theorem checked_decomposes {α : Type} [Fintype α] [DecidableEq α] {k n : ℕ}
    (order : α ≃ PhaseSplit.SplitVars k n) (p : CubicEncoding.Phase α) (z : ℤ)
    (accepted : (PhaseSplit.checked order p).value = some z) :
    z = CubicEncoding.gap p ∧ Decomposes (k + n) k (CubicEncoding.gap p) := by
  by_cases ok : PhaseSplit.Covered (CubicEncoding.relabel order p)
  · have hv := PhaseSplit.checked_correct order p ok
    refine ⟨Option.some.inj (accepted.symm.trans hv), ?_⟩
    simpa only [PhaseSplit.relabel_gap] using tagged_decomposes _ ok
  · rw [PhaseSplit.checked_rejects _ _ ok] at accepted
    contradiction

private theorem order_card {m k n : ℕ} (order : Fin m ≃ PhaseSplit.SplitVars k n) : m = k + n := by
  simpa [PhaseSplit.SplitVars, Fintype.card_sum] using Fintype.card_congr order

theorem compiled_width {m k n h : ℕ} (f : Std.Sat.CNF (Fin m))
    (order : Fin (CubicEncoding.variableCount f) ≃ PhaseSplit.SplitVars k n) (z j : ℤ)
    (count : (Fintype.card (ParsimoniousCNF.Models f) : ℤ) = 2 ^ h * (2 * j + 1))
    (accepted : (PhaseSplit.checked order (CubicEncoding.compile f)).value = some z) :
    m ≤ k + 2 * h + 1 := by
  have hd := (checked_decomposes order _ _ accepted).2
  rw [← order_card order] at hd
  have bound := compiler_scale (extra := 0) (scale := 0) f j count (by simpa using hd)
  simpa using bound

theorem verifier_width (V : Machine) (x : Word) {w t k n h : ℕ} (total : Thermal.TotalAt V x w t)
    (order : Fin (CubicEncoding.variableCount (ParsimoniousCNF.verifierCNF V x w t)) ≃
      PhaseSplit.SplitVars k n) (z j : ℤ)
    (count : (Fintype.card (Thermal.AcceptingCertificates V x w t) : ℤ) = 2 ^ h * (2 * j + 1))
    (accepted : (PhaseSplit.checked order (CubicEncoding.compile (ParsimoniousCNF.verifierCNF V x w t))).value
      = some z) :
    HistoryCNF.variableCount (HistoryCNF.siteCount V) w (t + t + 1) ≤ k + 2 * h + 1 := by
  apply compiled_width _ order z j _ accepted
  rwa [ParsimoniousCNF.model_count V x w t total]

theorem always_yes_width (x : Word) {t k n : ℕ} (ht : 1 ≤ t)
    (order : Fin (CubicEncoding.variableCount (ParsimoniousCNF.verifierCNF ParsimoniousCNF.alwaysYes x 0 t))
      ≃ PhaseSplit.SplitVars k n) (z : ℤ)
    (accepted : (PhaseSplit.checked order
      (CubicEncoding.compile (ParsimoniousCNF.verifierCNF ParsimoniousCNF.alwaysYes x 0 t))).value = some z) :
    HistoryCNF.variableCount (HistoryCNF.siteCount ParsimoniousCNF.alwaysYes) 0 (t + t + 1) ≤ k + 1 := by
  have hd := (checked_decomposes order _ _ accepted).2
  rw [← order_card order] at hd
  simpa using always_yes_bound (extra := 0) x ht (by simpa using hd)

theorem one_step_width (x : Word) {k n : ℕ}
    (order : Fin (CubicEncoding.variableCount (ParsimoniousCNF.verifierCNF ParsimoniousCNF.alwaysYes x 0 1))
      ≃ PhaseSplit.SplitVars k n) (z : ℤ)
    (accepted : (PhaseSplit.checked order
      (CubicEncoding.compile (ParsimoniousCNF.verifierCNF ParsimoniousCNF.alwaysYes x 0 1))).value = some z) :
    895 ≤ k := by
  have hd := (checked_decomposes order _ _ accepted).2
  rw [← order_card order] at hd
  simpa using one_step_budget (extra := 0) x (by simpa using hd)

private theorem branches_floor (k : ℕ) (f : Bits k → Meter ℤ) (hf : ∀ b, 1 ≤ (f b).work) :
    2 ^ k ≤ (PhaseSplit.branches k f).work := by
  induction k with
  | zero => exact hf Fin.elim0
  | succ k ih =>
    have lo := ih (fun b => f (Fin.cons false b)) (fun _ => hf _)
    have hi := ih (fun b => f (Fin.cons true b)) (fun _ => hf _)
    simp only [PhaseSplit.branches, pow_succ]
    omega

theorem run_floor {k n} (p : PhaseSplit.Phase k n) (ok : PhaseSplit.Covered p) :
    2 ^ k ≤ (PhaseSplit.run p ok).work := by
  exact branches_floor _ _ (fun a => by simp [PhaseSplit.leaf])

theorem checked_work_floor {α : Type} {k n : ℕ} (order : α ≃ PhaseSplit.SplitVars k n)
    (p : CubicEncoding.Phase α) (z : ℤ) (accepted : (PhaseSplit.checked order p).value = some z) :
    2 ^ k ≤ (PhaseSplit.checked order p).work := by
  unfold PhaseSplit.checked at accepted ⊢
  dsimp only at accepted ⊢
  split
  · rename_i check
    have hr := run_floor _ ((PhaseSplit.validate_spec _).1.mp check)
    dsimp only
    omega
  · rename_i check
    simp [check] at accepted

set_option exponentiation.threshold 1024 in
theorem one_step_work (x : Word) {k n : ℕ}
    (order : Fin (CubicEncoding.variableCount (ParsimoniousCNF.verifierCNF ParsimoniousCNF.alwaysYes x 0 1))
      ≃ PhaseSplit.SplitVars k n) (z : ℤ)
    (accepted : (PhaseSplit.checked order
      (CubicEncoding.compile (ParsimoniousCNF.verifierCNF ParsimoniousCNF.alwaysYes x 0 1))).value = some z) :
    2 ^ 895 ≤ (PhaseSplit.checked order
      (CubicEncoding.compile (ParsimoniousCNF.verifierCNF ParsimoniousCNF.alwaysYes x 0 1))).work :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (one_step_width x order z accepted)).trans
    (checked_work_floor _ _ _ accepted)

/-- m written cubic monomials on 3m distinct variables, with one independent AND per block. -/
def triples (m : ℕ) : CubicEncoding.Phase (Fin m × Fin 3) :=
  List.ofFn (fun i : Fin m => [(i, 0), (i, 1), (i, 2)])

def tripleSign (x : Bits 3) : ℤ := CubicEncoding.sign (x 0 && (x 1 && x 2))

private theorem sign_list {α : Type} (p : CubicEncoding.Phase α) (a : α → Bool) :
    CubicEncoding.sign (CubicEncoding.eval p a) = (p.map (fun l => CubicEncoding.sign (l.all a))).prod := by
  induction p with
  | nil => rfl
  | cons m p ih => simp [CubicEncoding.sign_xor, ih]

theorem triples_sign (m : ℕ) (a : (Fin m × Fin 3) → Bool) :
    CubicEncoding.sign (CubicEncoding.eval (triples m) a) = ∏ i, tripleSign (fun j => a (i, j)) := by
  rw [sign_list]
  simp [triples, List.map_ofFn, List.prod_ofFn, tripleSign, Function.comp_def]

theorem triple_sum : ∑ x : Bits 3, tripleSign x = 6 := by decide

theorem triples_gap (m : ℕ) : CubicEncoding.gap (triples m) = 6 ^ m := by
  unfold CubicEncoding.gap
  calc
    _ = ∑ x : Fin m → Bits 3, ∏ i, tripleSign (x i) := by
      apply Fintype.sum_equiv (Equiv.curry _ _ _)
      exact triples_sign m
    _ = ∏ _ : Fin m, ∑ x : Bits 3, tripleSign x := (Fintype.prod_sum (fun _ : Fin m => tripleSign)).symm
    _ = _ := by simp [triple_sum]

private def byCoordinate (m : ℕ) : (Fin m × Fin 3) ≃ (Fin m ⊕ (Fin m ⊕ Fin m)) where
  toFun := fun (i, j) => if j = 0 then .inl i else if j = 1 then .inr (.inl i) else .inr (.inr i)
  invFun := fun s => s.elim (fun i => (i, 0)) (Sum.elim (fun i => (i, 1)) (fun i => (i, 2)))
  left_inv := by
    rintro ⟨i, j⟩
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj with rfl | rfl | rfl <;> rfl
  right_inv := by rintro (i | i | i) <;> rfl

/-- The first variable of every block is fixed and the other two remain free. -/
def fixFirst (m : ℕ) : (Fin m × Fin 3) ≃ PhaseSplit.SplitVars m (m + m) :=
  (byCoordinate m).trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv)

theorem fixFirst_covered (m : ℕ) :
    PhaseSplit.Covered (CubicEncoding.relabel (fixFirst m) (triples m)) := by
  intro term ht
  obtain ⟨old, hold, rfl⟩ := List.mem_map.mp ht
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hold
  change (PhaseSplit.free [Sum.inl i, Sum.inr _, Sum.inr _]).length ≤ 2
  rfl

theorem triples_accepted (m : ℕ) : (PhaseSplit.checked (fixFirst m) (triples m)).value = some (6 ^ m) := by
  rw [PhaseSplit.checked_correct _ _ (fixFirst_covered m), triples_gap]

/-- The obstruction already holds for an arbitrary integer-weighted sum of large quadratic pieces. -/
theorem triples_decomposition_floor (m k : ℕ) (rep : Decomposes (3 * m) k ((6 : ℤ) ^ m)) : m ≤ k := by
  have oddPower : Odd ((3 : ℤ) ^ m) := (show Odd (3 : ℤ) from ⟨1, rfl⟩).pow
  obtain ⟨j, hj⟩ := oddPower
  have factor : (6 : ℤ) ^ m = 2 ^ m * (2 * j + 1) := by rw [← hj, ← mul_pow]; norm_num
  have bound := dimension_bound (n := 3 * m) (extra := 0) (scale := 0) factor (by simpa using rep)
  omega

theorem triples_width {k n} (m : ℕ) (order : (Fin m × Fin 3) ≃ PhaseSplit.SplitVars k n) (z : ℤ)
    (accepted : (PhaseSplit.checked order (triples m)).value = some z) : m ≤ k := by
  have hd := (checked_decomposes order _ _ accepted).2
  have dim : 3 * m = k + n := by
    simpa [PhaseSplit.SplitVars, Fintype.card_sum, Fintype.card_prod, Nat.mul_comm] using Fintype.card_congr order
  rw [← dim, triples_gap] at hd
  exact triples_decomposition_floor _ _ hd

theorem triples_split_work {k n} (m : ℕ) (order : (Fin m × Fin 3) ≃ PhaseSplit.SplitVars k n) (z : ℤ)
    (accepted : (PhaseSplit.checked order (triples m)).value = some z) :
    2 ^ m ≤ (PhaseSplit.checked order (triples m)).work :=
  (Nat.pow_le_pow_right (by decide) (triples_width m order z accepted)).trans (checked_work_floor _ _ _ accepted)

/-- Factorized evaluator for this explicitly given family. It multiplies by six using
two left shifts and one addition, charging enough digits for all three operations. -/
def factorized : ℕ → Meter ℕ
  | 0 => ⟨1, 1⟩
  | m + 1 =>
    let r := factorized m
    ⟨(r.value <<< 1) + (r.value <<< 2), r.work + 3 * (3 * m + 4)⟩

theorem factorized_value (m : ℕ) : (factorized m).value = 6 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [factorized, ih, Nat.shiftLeft_eq, pow_succ]; omega

theorem factorized_correct (m : ℕ) : ((factorized m).value : ℤ) = CubicEncoding.gap (triples m) := by
  rw [factorized_value, triples_gap]
  norm_cast

theorem factorized_bits (m : ℕ) : (factorized m).value ≤ 2 ^ (3 * m) := by
  rw [factorized_value, pow_mul]
  exact Nat.pow_le_pow_left (by decide) m

theorem factorized_work (m : ℕ) : (factorized m).work ≤ (3 * m + 4) ^ 2 := by
  induction m with
  | zero => decide
  | succ m ih => simp only [factorized]; nlinarith only [ih]

end PhysicalPnp.PhaseSplitBounds
