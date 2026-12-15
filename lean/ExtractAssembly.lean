import ExtractPublic
import ExtractSearch

/-! Verified search from the single public bias premise, for all CNF
incidence tables. The functions below do not accept any tag or witness. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

open Source Schedule

def unpack (n u : ℕ) : Bits n := fun i => if u.testBit i.val then 1 else 0

theorem unpack_value {n} (x : Bits n) : unpack n (value x) = x := by
  have step (k : ℕ) (i : Fin n) (hi : i.val < k) :
      (if (low x k).testBit i.val then (1:Bit) else 0) = x i := by
    induction k with
    | zero => omega
    | succ k ih =>
      rw [low,Nat.testBit_two_pow_mul_add _ (low_lt x k)]
      by_cases h : i.val < k
      · rw [if_pos h]; exact ih h
      · rw [if_neg h]
        have he : k = i.val := by omega
        rw [he,digit_at,Nat.sub_self]
        rcases cases_bit (x i) with h0|h0 <;> rw [h0] <;> decide
  exact funext fun i => step n i i.isLt

def digits (n : ℕ) : Bits n ≃ Fin (2^n) :=
  let f : Bits n → Fin (2^n) := fun x => ⟨value x,low_lt x n⟩
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun x y e => value_injective (congrArg Fin.val e), by simp [Bits]⟩)

theorem digits_inverse {n} (i : Fin (2^n)) : (digits n).symm i = unpack n i.val := by
  obtain ⟨x,rfl⟩ := (digits n).surjective i
  rw [Equiv.symm_apply_apply]
  exact (unpack_value x).symm

def menuCode (l K : ℕ) :
    (Walsh.Guess (Fin l) × Slots K) ≃ Fin (2*2^l * (D K * D K)) :=
  pairCode (pairCode (Equiv.refl _) (digits _)) finProdFinEquiv

def entries (l K : ℕ) := List.ofFn (menuCode l K).symm

theorem covers {l K} (a : Walsh.Guess (Fin l) × Slots K) : a ∈ entries l K :=
  List.mem_ofFn.mpr ⟨menuCode l K a,Equiv.symm_apply_apply _ _⟩

def solver {n : ℕ} (R : Reader Query) (M : CNF n) (K e : ℕ) :
    Search (Fin (ell e (count n K))) (Slots K) (Fin (widthTag (count n K))) (Fin n)
      (History (count n K)) Query where
  reader := R
  public := question (active M K)
  loc := location n K
  menu := entries _ _
  check := verify M

abbrev Tapes (e N : ℕ) :=
  Fin (reps e N) → Draw (Fin (ell e N)) (Fin (widthTag N)) (History N) (steps e N)

def run {n : ℕ} (R : Reader Query) (c e : ℕ) (M : CNF n)
    (tape : Tapes e (count n (limit c e n))) : Option (Bits n) :=
  (solver R M (limit c e n) e).run tape

theorem run_safe {n : ℕ} (R : Reader Query) (c e : ℕ) (M : CNF n)
    (tape : Tapes e (count n (limit c e n))) (y : Bits n)
    (ok : run R c e M tape = some y) : verify M y = true :=
  (solver R M (limit c e n) e).safe _ _ ok

set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048

theorem solver_yes {n K c e : ℕ} {R : Reader Query} {E : Tag} (premise : Bias R E c e)
    (M : CNF n) (x : Bits n) (hx : verify M x = true)
    (long : n ≤ K) (large : 8 ≤ count n K) (enough : c ≤ count n K)
    (th : 1/(2:ℝ)^K ≤ threshold e (count n K)) :
    1/2 ≤ 𝔼 tape : Tapes e (count n K), found ((solver R M K e).run tape) := by
  have sat := yes_lift M K hx
  have claim := premise _ (by omega : 3 ≤ count n K) enough (active M K)
    (ordered_sorted _) sat
  have hq : count n K + 2 ≤ q (count n K) := ceil_le _
  exact Search.yes (solver R M K e) sat
    (by rw [Fintype.card_fin]; exact hq) (by omega)
    claim covers (exposure M E long) (honest M)
    (threshold_pos _ _) th (by rw [Fintype.card_fin,Fintype.card_fin]; exact table_spec _ _)
    (steps_pos _ _) (time_spec _ _) (margin_pos _ _) (gap_spec _ _) (many_spec _ _)

theorem run_yes {n c e : ℕ} {R : Reader Query} {E : Tag} (premise : Bias R E c e)
    (M : CNF n) (hx : ∃ x, verify M x = true) :
    1/2 ≤ 𝔼 tape : Tapes e (count n (limit c e n)), found (run R c e M tape) := by
  obtain ⟨x,h⟩ := hx
  have hb : n + c + 144 ≤ lengthBase c e n := by unfold lengthBase; omega
  have hk : lengthBase c e n ≤ limit c e n := by unfold limit; nlinarith
  have hn : lengthBase c e n ≤ count n (limit c e n) := base_le_count _ _
  exact solver_yes premise M x h (by omega) (by omega) (by omega) (cutoff_spec c e n)

#print axioms run_safe
#print axioms run_yes
end
end PublicExtraction
