import PhysicalPnp.WiringCrossedReadout

/-! A bounded version of the curve construction. Each block computes its
two counts from the same finite table. Five divisibility tests suffice
to extract any local unit. Costs below count row tests on indexed bits. -/
namespace PhysicalPnp.WiringCrossed.Work

open WiringCurve

def rows (π : SharingCircle.Order 12) (x : BlockBits) : List Bool :=
  List.ofFn fun s => decide ((x s).toNat + (following x (x 0) s).toNat + (x (π s)).toNat = 1)

def candidates (π : SharingCircle.Order 12) : Finset BlockBits :=
  Finset.univ.filter fun x => (rows π x).all id

def totals (π : SharingCircle.Order 12) : ℕ × ℕ :=
  let valid := candidates π
  ((valid.filter (fun x => x 0 = false)).card, (valid.filter (fun x => x 0 = true)).card)

private theorem half (π : SharingCircle.Order 12) (b : Bool) :
    (candidates π).filter (fun x => x 0 = b) = choices π b := by
  ext x
  have table : (rows π x).all id = true ↔ Local π x (x 0) := by
    rw [List.all_eq_true]
    constructor
    · intro h s
      exact of_decide_eq_true (h _ (List.mem_ofFn.mpr ⟨s,rfl⟩))
    · intro h v hv
      obtain ⟨s,rfl⟩ := List.mem_ofFn.mp hv
      exact decide_eq_true (h s)
  simp only [candidates, choices, Finset.mem_filter, Finset.mem_univ, true_and, table]
  by_cases h : x 0 = b <;> simp [h]

theorem totals_eq (π : SharingCircle.Order 12) :
    totals π = (count π false, count π true) := by rw [totals,half,half]; rfl

theorem row_tests (π : SharingCircle.Order 12) :
    (∑ x : BlockBits, (rows π x).length) = 49152 := by simp [rows, BlockBits]

private theorem small (π : SharingCircle.Order 12) (b : Bool) : count π b ≤ 4096 := by
  simpa [count, BlockBits] using Finset.card_le_univ (choices π b)

def boundedUnit : ℕ → ℕ → Five.Scalar
  | 0, m => m
  | t+1, m => if m = 0 then 0 else if 5 ∣ m then boundedUnit t (m / 5) else m

theorem bounded_eq (t m : ℕ) (bound : m < 5 ^ (t+1)) : boundedUnit t m = unit m := by
  induction t generalizing m with
  | zero =>
    have h : m < 5 := bound
    rw [boundedUnit, unit]
    split
    next eq => simp [eq]
    next ne =>
      have nd : ¬ 5 ∣ m := fun d => (Nat.not_le.mpr h) (Nat.le_of_dvd (by omega) d)
      rw [if_neg nd]
  | succ t ih =>
    rw [boundedUnit, unit]
    by_cases z : m = 0
    · simp [z]
    · by_cases d : 5 ∣ m
      · simp only [if_neg z, if_pos d]
        apply ih
        rw [pow_succ] at bound
        omega
      · simp only [if_neg z, if_neg d]

def evaluate (ps : Program k) : Five.Scalar :=
  let pairs := List.ofFn fun j => let c := totals (ps j); (boundedUnit 5 c.1, boundedUnit 5 c.2)
  (pairs.map Prod.fst).prod ^ 2 - 2 * (pairs.map Prod.snd).prod ^ 2

theorem evaluate_eq (ps : Program k) : evaluate ps = coefficient ps := by
  have localEq (j : Fin k) (b : Bool) :
      boundedUnit 5 (count (ps j) b) = unit (count (ps j) b) :=
    bounded_eq _ _ (lt_of_le_of_lt (small _ _) (by decide))
  simp [evaluate, totals_eq, localEq, List.map_ofFn, Function.comp_def, coefficient, channel,
    Fin.prod_ofFn]

theorem schedule (ps : Program k) :
    (∑ j : Fin k, ∑ x : BlockBits, (rows (ps j) x).length) = 49152 * k ∧
    (Finset.univ : Finset (Five.Scalar × Five.Scalar)).card = 25 := by
  constructor
  · simp [row_tests, Nat.mul_comm]
  · decide

theorem exact (ps : Program k) : Five.trace (evaluate ps) ≠ 0 ↔ HistoryCNF.BinarySAT (file ps) := by
  rw [evaluate_eq, curve_iff]

end PhysicalPnp.WiringCrossed.Work
