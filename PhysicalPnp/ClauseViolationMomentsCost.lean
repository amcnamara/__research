import PhysicalPnp.ClauseViolationMoments
import Mathlib.Data.Nat.Size

/-! Costs of the public-clause moment evaluator. List work counts every
inspected clause, copied literal, pin head and pin-key comparison. -/
namespace PhysicalPnp.ClauseViolationMoments

open LocalReferenceSpin (Formula)
open Std.Sat

def literalCount (F : Formula n) : ℕ := (F.map List.length).sum

theorem clause_length_le {F : Formula n} {c : CNF.Clause (Fin n)} (hc : c ∈ F) :
    c.length ≤ literalCount F := List.le_sum_of_mem (List.mem_map_of_mem hc)

def scanBound (pins clauses literals k : ℕ) : ℕ :=
  ((pins+k*literals+1)^2 + clauses + literals + 1) * (clauses+1)^k

private theorem sum_fence (cs : List α) (f s : α → ℕ) (B : ℕ) (h : ∀ c ∈ cs, f c ≤ B) :
    (cs.map (fun c => f c+s c)).sum ≤ cs.length * B + (cs.map s).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have head := h c (List.mem_cons_self ..)
    have tail := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem list_inspections (F : Formula n) (pins : Pins n) (k : ℕ) :
    (run F k pins).scans ≤ scanBound pins.length F.length (literalCount F) k := by
  induction k generalizing pins with
  | zero =>
    simpa [run, scanBound] using
      (show (analyze pins).scans ≤ (pins.length+1)^2+F.length+literalCount F+1 from
        (analyze_scans pins).trans (by omega))
  | succ k ih =>
    let l := literalCount F
    let a := (pins.length+(k+1)*l+1)^2 + F.length+l+1
    let B := a * (F.length+1)^k
    have below : ∀ c ∈ F, (run F k (prepare pins c).1).scans ≤ B := by
      intro c hc
      apply (ih (prepare pins c).1).trans
      apply Nat.mul_le_mul_right
      have len : c.length ≤ l := clause_length_le hc
      have room : (prepare pins c).1.length+k*l+1 ≤ pins.length+(k+1)*l+1 := by
        rw [prepare_length,Nat.succ_mul]
        omega
      have sq := Nat.pow_le_pow_left room 2
      dsimp [a]
      exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right sq _) _) _
    have sum := sum_fence F (fun c => (run F k (prepare pins c).1).scans) List.length B below
    change _ ≤ F.length * B + l at sum
    have room : F.length+l ≤ B := by
      have powpos : 0 < (F.length+1)^k := pow_pos (by omega) _
      calc
        F.length+l ≤ a := by dsimp [a]; omega
        _ = a*1 := by simp
        _ ≤ B := Nat.mul_le_mul_left _ (by omega)
    simp only [run, collect_scans, prepare_scans]
    calc
      _ ≤ F.length*B+l+F.length := Nat.add_le_add_right sum _
      _ ≤ B*(F.length+1) := by rw [Nat.mul_succ,Nat.mul_comm B]; omega
      _ = scanBound pins.length F.length (literalCount F) (k+1) := by
        simp only [B,a,l,scanBound,Nat.pow_succ,Nat.mul_assoc]

/-- With the moment order held fixed, list inspections are polynomial of
degree at most `k+2` in the number of supplied records. -/
theorem inspection_polynomial (F : Formula n) (pins : Pins n) (k : ℕ) :
    (run F k pins).scans ≤ ((k+1)^2+1) *
      (pins.length+F.length+literalCount F+1)^(k+2) := by
  let r := pins.length+F.length+literalCount F+1
  have a : pins.length+k*literalCount F+1 ≤ (k+1)*r := by
    rw [Nat.succ_mul]
    have := Nat.mul_le_mul_left k (show literalCount F ≤ r by dsimp [r]; omega)
    dsimp [r] at *
    omega
  have b : F.length+literalCount F+1 ≤ r^2 := by
    have pos : 1 ≤ r := by dsimp [r]; omega
    calc
      _ ≤ r := by dsimp [r]; omega
      _ ≤ r^2 := by simpa [sq] using Nat.mul_le_mul_left r pos
  have a2 := Nat.pow_le_pow_left a 2
  have factor : (pins.length+k*literalCount F+1)^2+F.length+literalCount F+1 ≤
      ((k+1)^2+1)*r^2 := by
    calc
      _ ≤ ((k+1)*r)^2+r^2 := by omega
      _ = _ := by ring
  have branches := Nat.pow_le_pow_left (show F.length+1 ≤ r by dsimp [r]; omega) k
  calc
    _ ≤ scanBound pins.length F.length (literalCount F) k := list_inspections ..
    _ ≤ (((k+1)^2+1)*r^2)*r^k := Nat.mul_le_mul factor branches
    _ = ((k+1)^2+1)*r^(k+2) := by rw [pow_add]; ring

theorem moment_le (F : Formula n) (pins : Pins n) (k : ℕ) :
    moment F pins k ≤ 2^n * F.length^k := by
  rw [moment_eq]
  calc
    _ ≤ ∑ _ : Fin n → Bool, F.length^k := by
      apply Finset.sum_le_sum
      intro x _
      split
      · exact Nat.pow_le_pow_left (List.length_filter_le ..) _
      · exact Nat.zero_le _
    _ = 2^n * F.length^k := by simp [Fintype.card_fun]

/-- Output width in bits, including the all-assignments zeroth moment. -/
theorem moment_bits (F : Formula n) (pins : Pins n) (k : ℕ) :
    (moment F pins k).size ≤ n + k * F.length.size + 1 := by
  apply Nat.size_le.mpr
  calc
    _ ≤ 2^n * F.length^k := moment_le ..
    _ ≤ 2^n * (2^F.length.size)^k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_size_self _).le k)
    _ = 2^(n+k*F.length.size) := by rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm F.length.size]
    _ < 2^(n+k*F.length.size+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

end PhysicalPnp.ClauseViolationMoments
