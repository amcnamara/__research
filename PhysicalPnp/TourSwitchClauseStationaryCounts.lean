import PhysicalPnp.TourSwitchClauseStationary
import PhysicalPnp.ClauseProductMean

/-! On an actual compiled clause program the stationary rank is exactly one
plus the number of failed clause occurrences times the number of nonzero
phases. Its mean over independent Boolean settings is the ordinary clause
violation mean under those same biases. -/
namespace PhysicalPnp.TourSwitchClauseRouter

open Equiv Equiv.Perm Std.Sat

theorem prime_generates (r : Block b→Phase s) (prime : Nat.Prime (s+1)) (j : Block b) (on_ : r j≠0) :
    IsUnit (r j) := by
  apply (TourSwitchTranslation.inverse_iff _).1
  apply (TourSwitchTranslation.coprime_iff _).2
  apply (prime.coprime_iff_not_dvd.mpr _).symm
  exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (fun h=>on_ (Fin.ext h))) (r j).isLt

private theorem failedSum (F : CNF (Fin n)) (a : Fin n→Bool) :
    (∑j : Fin F.length, if (F.get j).eval a then (0:ℕ) else 1)=EqualityChainCut.violations F a := by
  induction F with
  | nil => simp [EqualityChainCut.violations]
  | cons c F ih =>
    change (∑j : Fin (F.length+1), if ((c::F).get j).eval a then (0:ℕ) else 1)=_
    rw [Fin.sum_univ_succ]
    change (if c.eval a then 0 else 1)+(∑j : Fin F.length,if (F.get j).eval a then 0 else 1)=_
    rw [ih]
    cases h : c.eval a <;> simp [EqualityChainCut.violations,h,Nat.add_comm]

theorem failed_blocks (F : CNF (Fin n)) (a : Fin n→Bool) (s : ℕ) (large : ∀c∈F,c.length<s+1)
    (positive : 1<s+1) :
    Fintype.card {j // countRow s F a j=0}=EqualityChainCut.violations F a := by
  have nonzero : (1:Phase s)≠0 := by
    intro eq
    have bad := congrArg Fin.val eq
    simp [Fin.val_one',Nat.mod_eq_of_lt positive] at bad
  rw [Fintype.card_subtype,Finset.card_filter,Fin.sum_univ_succ,←failedSum]
  simp only [countRow,Fin.cons_zero,if_neg nonzero,zero_add,Fin.cons_succ]
  apply Finset.sum_congr rfl
  intro j _
  have valid := row_active s F a j (large _ (List.get_mem ..))
  cases bit : (F.get j).eval a with
  | false =>
    have off : countRow s F a j.succ=0 := by
      by_contra nz
      rw [bit] at valid
      exact Bool.false_ne_true (valid.mp nz)
    change (if countRow s F a j.succ=0 then 1 else 0)=1
    rw [if_pos off]
  | true =>
    change (if countRow s F a j.succ=0 then 1 else 0)=0
    rw [if_neg (valid.mpr bit)]

theorem slot_prime (F : CNF (Fin n)) : Nat.Prime (slots F+1) := by
  rw [slot_count]; exact (modulus_spec _).1

theorem slot_large (F : CNF (Fin n)) (c : CNF.Clause (Fin n)) (hc : c∈F) : c.length<slots F+1 := by
  rw [slot_count]
  exact (Nat.le_succ_of_le (width_ge F c hc)).trans_lt (modulus_spec _).2.1

noncomputable def orbitCount (p : Perm V) := Nat.card (Quotient (SameCycle.setoid p))

theorem program_orbits (F : CNF (Fin n)) (a : Fin n→Bool) :
    orbitCount (program (slots F) F a)=1+slots F*EqualityChainCut.violations F a := by
  rw [orbitCount,program_eq,orbit_count _ (prime_generates _ (slot_prime F)),
    failed_blocks F a _ (slot_large F) (slot_prime F).two_le]

theorem program_records (F : CNF (Fin n)) (a : Fin n→Bool) (A : Type*) [Fintype A] :
    Nat.card (Stationary (program (slots F) F a) A) =
      (Fintype.card A)^(1+slots F*EqualityChainCut.violations F a) := by
  rw [program_eq,record_count _ (prime_generates _ (slot_prime F)),
    failed_blocks F a _ (slot_large F) (slot_prime F).two_le]

end PhysicalPnp.TourSwitchClauseRouter
