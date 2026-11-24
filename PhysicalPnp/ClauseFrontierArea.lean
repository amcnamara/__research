import PhysicalPnp.ClauseFrontierChainScale
import PhysicalPnp.AreaSimulation

/-! Charge the number of distinguishable hidden labels and the explicit
row budget of each label separately. An entropy/area assumption converts
the label lower bound into physical area, in the same units as the lattice
comparison. This statement assumes a continuation CNF for each label. -/
namespace PhysicalPnp.ClauseFrontier

open Std.Sat

def flattenRegister (rows : Fin D → Frontier α) : Frontier α := (List.ofFn rows).flatten

theorem register_exact (rows : Fin D → Frontier α) (x : α → Bool) :
    accepts (flattenRegister rows) x = true ↔ ∃ i, accepts (rows i) x = true := by
  simp only [flattenRegister,accepts,List.any_eq_true,List.mem_flatten,List.mem_ofFn]
  constructor
  · rintro ⟨F,⟨fs,⟨i,rfl⟩,mem⟩,yes⟩
    exact ⟨i,F,mem,yes⟩
  · rintro ⟨i,F,mem,yes⟩
    exact ⟨F,⟨_,⟨i,rfl⟩,mem⟩,yes⟩

theorem register_size (rows : Fin D → Frontier α) (S : ℕ) (storage : ∀ i, headers (rows i) ≤ S) :
    headers (flattenRegister rows) ≤ D*S := by
  have bound (blocks : List (Frontier α)) (small : ∀ block ∈ blocks, headers block ≤ S) :
      headers blocks.flatten ≤ blocks.length*S := by
    induction blocks with
    | nil => simp [headers]
    | cons block tail ih =>
      have head := small block (by simp)
      have rest := ih (fun f mem => small f (by simp [mem]))
      have add (u v : Frontier α) : headers (u++v) = headers u + headers v := by
        simp [headers,List.flatten_append]
        omega
      rw [List.flatten_cons,add,List.length_cons,Nat.succ_mul,Nat.add_comm (tail.length*S)]
      exact Nat.add_le_add head rest
  simpa only [flattenRegister,List.length_ofFn] using bound (List.ofFn rows)
    (fun fs mem => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem; exact storage i)

theorem label_budget (A B a b : ℕ) :
    ∃ k > 0, ∃ start : ℕ, ∀ m ≥ start, ∀ D, ∀ rows : Fin D → Frontier (Fin (arity k m)),
      (∀ x, (∃ i, accepts (rows i) x = true) ↔ ClauseOverlapLadder.total x = true) →
      (∀ i, headers (rows i) ≤ A*((sourceWord (arity k m)).length+1)^a) →
      B*((sourceWord (arity k m)).length+1)^b < D := by
  obtain ⟨k,good,N,large⟩ := chain_cover (B*A) (b+a)
  refine ⟨k,good,N,?_⟩
  intro m hm D rows eq perLabel
  have cost := large _ hm (flattenRegister rows) (fun x => Bool.eq_iff_iff.mpr ((register_exact ..).trans (eq x)))
  have floor := cost.trans_le (register_size rows _ perLabel)
  by_contra! small
  have cap := Nat.mul_le_mul_right (A*((sourceWord (arity k m)).length+1)^a) small
  rw [pow_add] at floor
  nlinarith

/-- With positive Planck area, a log-dimension bound prices the extra
label memory needed to keep each setting's list polynomial in the file. -/
theorem label_area (A B a b : ℕ) (nonzero : 0 < B) :
    ∃ k > 0, ∃ start : ℕ, ∀ m ≥ start, ∀ D, ∀ rows : Fin D → Frontier (Fin (arity k m)),
      (∀ x, (∃ i, accepts (rows i) x = true) ↔ ClauseOverlapLadder.total x = true) →
      (∀ i, headers (rows i) ≤ A*((sourceWord (arity k m)).length+1)^a) →
      ∀ area planckArea : ℝ, 0 < planckArea → Real.log D ≤ area/(4*planckArea) →
      4*planckArea*Real.log (B*((sourceWord (arity k m)).length+1)^b : ℕ) < area := by
  obtain ⟨k,good,N,large⟩ := label_budget A B a b
  refine ⟨k,good,N,?_⟩
  intro m hm D rows eq perLabel area planckArea positive capacity
  let limit := B*((sourceWord (arity k m)).length+1)^b
  have bound : limit < D := large _ hm D rows eq perLabel
  have pos : 0 < limit := Nat.mul_pos nonzero (Nat.pow_pos (Nat.succ_pos _))
  have logs := Real.log_lt_log (show 0 < (limit:ℝ) by exact_mod_cast pos) (show (limit:ℝ) < D by exact_mod_cast bound)
  have strict := (lt_div_iff₀ (by positivity : 0 < 4*planckArea)).mp (logs.trans_le capacity)
  simpa only [mul_comm (Real.log (limit:ℝ))] using strict

end PhysicalPnp.ClauseFrontier
