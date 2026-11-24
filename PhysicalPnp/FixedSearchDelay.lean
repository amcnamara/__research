import PhysicalPnp.FixedSearchPadded
import Mathlib.Tactic.Linarith

/-! Counting the possible replies behind a causal prefix gives a linear
worst-case delay in the ordinary raw input length for the fixed search. -/
namespace PhysicalPnp.FixedSearch.Padded

open Std.Sat
open private frame emitLiteral from PhysicalPnp.HistoryCNF

/-- Each pair of candidate number and stage proposes one assignment on the
entire family while the differing literals lie outside its readable prefix. -/
theorem missed_target (t : ℕ) (a : Fin d) (many : (t+1)^2 < 2^d) :
    ∃ v : Fin d → Bool, search t (file t a v) = none := by
  let predicted (pair : Fin (t+1) × Fin (t+1)) : Fin d → Bool :=
    assignment (bits (catalog pair.2.val) pair.1.val t a (fun _ => false)) ∘ coordinate
  have incomplete : ¬ Function.Surjective predicted := by
    intro full
    have size := Fintype.card_le_of_surjective predicted full
    simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,←sq] at size
    omega
  unfold Function.Surjective at incomplete
  push_neg at incomplete
  obtain ⟨v,absent⟩ := incomplete
  refine ⟨v,?_⟩
  cases h : search t (file t a v) with
  | none => rfl
  | some w =>
    obtain ⟨u,short,hit⟩ := (search_hits t (file t a v)).mp (by simp [h])
    obtain ⟨i,listed,ok⟩ := (stage_hits ..).mp hit
    have required := trial_forces (catalog i) u t a v ok
    rw [blind (catalog i) u t a v (fun _ => false) short] at required
    exact False.elim (absent ⟨⟨u,by omega⟩,⟨i,by omega⟩⟩ required)

theorem pad_length (t : ℕ) (a : Fin d) (zero : a.val = 0) : (commonBits (pad t a)).length = 8*t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (true :: (frame emitLiteral [(a.val,true),(a.val,false)] ++ commonBits (pad t a))).length = _
    simp only [zero,List.length_cons,List.length_append,ih]
    rw [show (frame emitLiteral [(0,true),(0,false)]).length = 7 by simp [frame,emitLiteral]]
    omega

theorem file_length (t : ℕ) (a : Fin d) (zero : a.val=0) (v : Fin d → Bool) :
    8*t ≤ (file t a v).length ∧ (file t a v).length ≤ 8*t+1+(2*d.size+3)*(2*d) := by
  rw [file,formula,serialize_append,List.length_append,pad_length t a zero]
  have records : LocalCNF.records (units v) = 2*d := by
    simp [LocalCNF.records,units,List.map_map,Function.comp_def,List.sum_replicate_nat,mul_comm]
  have bound := HistoryCNF.serialize_length (units v)
  rw [records] at bound
  omega

private theorem square_le_power (k : ℕ) : (k+1)^2 ≤ 4*2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases k with _ | _ | k
    · decide
    · decide
    · rw [pow_succ (2:ℕ) (k+2)]
      nlinarith [Nat.zero_le (k*k)]

private theorem power_size_upper (t : ℕ) : 2^(t+1).size ≤ 2*(t+1) := by
  have pos : 0 < (t+1).size := Nat.size_pos.mpr (by omega)
  have bound : 2^((t+1).size-1) ≤ t+1 := Nat.lt_size.mp (by omega)
  calc
    _ = 2^((t+1).size-1+1) := by rw [Nat.sub_add_cancel pos]
    _ ≤ 2*(t+1) := by rw [pow_succ]; omega

/-- On every prescribed guest-step horizon, a uniquely satisfiable file of
linear length misses all the checked guesses. Its unit clauses give its
entire assignment once they are visible. -/
theorem linear_delay (t : ℕ) : ∃ (d : ℕ) (a : Fin d) (v : Fin d → Bool),
    8*t ≤ (file t a v).length ∧ (file t a v).length ≤ 200*(t+1) ∧
    HistoryCNF.BinarySAT (file t a v) ∧ search t (file t a v) = none := by
  let k := (t+1).size
  let d := 2*k+1
  let a : Fin d := ⟨0,by dsimp [d]; omega⟩
  have many : (t+1)^2 < 2^d := by
    have h : t+1 < 2^k := Nat.lt_size_self _
    have h' : (t+1)^2 < (2^k)^2 := by exact Nat.pow_lt_pow_left h (by decide)
    dsimp [d]
    rw [pow_succ (2:ℕ) (2*k), Nat.mul_comm 2 k,pow_mul]
    omega
  obtain ⟨v,miss⟩ := missed_target t a many
  obtain ⟨left,right⟩ := file_length t a rfl v
  have binary : d.size ≤ d := Nat.size_le.mpr Nat.lt_two_pow_self
  have cheap := Nat.mul_le_mul_right (2*d) (show 2*d.size+3 ≤ 2*d+3 by omega)
  have small := square_le_power k
  have power : 2^k ≤ 2*(t+1) := power_size_upper t
  dsimp only [d] at cheap
  refine ⟨d,a,v,left,?_,satisfiable t a v,miss⟩
  dsimp only [d] at right
  nlinarith [Nat.zero_le (k*k)]

end PhysicalPnp.FixedSearch.Padded
