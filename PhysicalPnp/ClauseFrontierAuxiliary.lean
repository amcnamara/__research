import PhysicalPnp.ClauseFrontierChainScale

/-! A continuation table may retain hidden bits interpreted existentially.
Fixing their values turns the table into an ordinary union of CNFs. This
charges the number of hidden settings as well as the explicit clauses. -/
namespace PhysicalPnp.ClauseFrontier

open Std.Sat

def pinAuxRow (u : Fin h → Bool) : CNF.Clause (α ⊕ Fin h) → Option (CNF.Clause α)
  | [] => some []
  | (.inl i,b)::rest => (pinAuxRow u rest).map ((i,b)::·)
  | (.inr i,b)::rest => if u i == b then none else pinAuxRow u rest

def pinAux (u : Fin h → Bool) (F : CNF (α ⊕ Fin h)) : CNF α := F.filterMap (pinAuxRow u)

theorem pinAuxRow_eval (c : CNF.Clause (α ⊕ Fin h)) (u : Fin h → Bool) (x : α → Bool) :
    ((pinAuxRow u c).map (CNF.Clause.eval x)).getD true = c.eval (Sum.elim x u) := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    rcases l with ⟨i|i,b⟩
    · cases tail : pinAuxRow u c <;> simp [pinAuxRow,tail] at ih ⊢ <;> simp [←ih]
    · by_cases hit : u i = b <;> simp [pinAuxRow,hit,ih]

theorem pinAux_eval (F : CNF (α ⊕ Fin h)) (u : Fin h → Bool) (x : α → Bool) :
    (pinAux u F).eval x = F.eval (Sum.elim x u) := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    have val := pinAuxRow_eval c u x
    cases p : pinAuxRow u c <;> simp [pinAux,p] at ih val ⊢ <;> simp [←val,ih]

/-- Enumerate only the remembered hidden bits. Each alternative contributes
at most its original number of rows at each setting. -/
def expandAux (fs : Frontier (α ⊕ Fin h)) : Frontier α :=
  (Transmission.assignments h).flatMap (fun u => fs.map (pinAux u))

theorem expandAux_iff (fs : Frontier (α ⊕ Fin h)) (x : α → Bool) :
    accepts (expandAux fs) x = true ↔ ∃ u, accepts fs (Sum.elim x u) = true := by
  simp only [expandAux,accepts,List.any_flatMap,List.any_map,Function.comp_def,pinAux_eval,
    List.any_eq_true,Transmission.mem_assignments,true_and]

private theorem map_headers (fs : Frontier (α ⊕ Fin h)) (u : Fin h → Bool) :
    headers (fs.map (pinAux u)) ≤ headers fs := by
  have rows : (fs.map (pinAux u)).flatten.length ≤ fs.flatten.length := by
    induction fs with
    | nil => rfl
    | cons F fs ih =>
      simp only [List.map_cons,List.flatten_cons,List.length_append]
      exact Nat.add_le_add (List.length_filterMap_le ..) ih
  exact Nat.add_le_add (by simp) rows

theorem expandAux_size (fs : Frontier (α ⊕ Fin h)) :
    headers (expandAux fs) ≤ 2^h * headers fs := by
  have add (A B : Frontier α) : headers (A++B) = headers A + headers B := by
    simp [headers,List.flatten_append]
    omega
  have bound (us : List (Fin h → Bool)) : headers (us.flatMap (fun u => fs.map (pinAux u))) ≤ us.length * headers fs := by
    induction us with
    | nil => simp [headers]
    | cons u us ih =>
      rw [List.flatMap_cons,add,List.length_cons,Nat.succ_mul,Nat.add_comm (us.length*_)]
      exact Nat.add_le_add (map_headers fs u) ih
  simpa only [expandAux,Transmission.length_assignments] using bound (Transmission.assignments h)

/-- A polynomial number of explicit clause records and a polynomial number
of hidden configurations cannot jointly represent this projected family. -/
theorem hidden_tradeoff (C d : ℕ) :
    ∃ k > 0, ∃ start : ℕ, ∀ m ≥ start, ∀ h, ∀ fs : Frontier (Fin (arity k m) ⊕ Fin h),
      (∀ x, (∃ u, accepts fs (Sum.elim x u) = true) ↔ ClauseOverlapLadder.total x = true) →
      C*((sourceWord (arity k m)).length+1)^d < 2^h * headers fs := by
  obtain ⟨k,good,N,lower⟩ := chain_cover C d
  refine ⟨k,good,N,?_⟩
  intro m hm h fs valid
  apply (lower m hm (expandAux fs) ?_).trans_le (expandAux_size fs)
  intro x
  exact Bool.eq_iff_iff.mpr ((expandAux_iff fs x).trans (valid x))

theorem hidden_configurations (A B a b : ℕ) :
    ∃ k > 0, ∃ start : ℕ, ∀ m ≥ start, ∀ h, ∀ fs : Frontier (Fin (arity k m) ⊕ Fin h),
      (∀ x, (∃ u, accepts fs (Sum.elim x u) = true) ↔ ClauseOverlapLadder.total x = true) →
      headers fs ≤ A*((sourceWord (arity k m)).length+1)^a →
      B*((sourceWord (arity k m)).length+1)^b < 2^h := by
  obtain ⟨k,ok,N,lower⟩ := hidden_tradeoff (B*A) (b+a)
  refine ⟨k,ok,N,?_⟩
  intro m hm h fs valid small
  by_contra! short
  have cap := Nat.mul_le_mul short small
  have tooBig := lower m hm h fs valid
  rw [pow_add] at tooBig
  exact (by nlinarith : False)

end PhysicalPnp.ClauseFrontier
