import PhysicalPnp.TourSwitchClauseStationaryCounts
import PhysicalPnp.HotReadout

/-! The total number of stationary binary records over all shared switch
settings has an integer digit equal to the number of models modulo a
known power of two. Each of h binary records sees the same switches. -/
namespace PhysicalPnp.TourSwitchClauseRouter

open Equiv Std.Sat

abbrev Replica (h : ℕ) := Fin h→Bool

abbrev Ensemble (F : CNF (Fin n)) (h : ℕ) :=
  Σ a : Fin n→Bool, Stationary (program (slots F) F a) (Replica h)

def radix (F : CNF (Fin n)) (h : ℕ) := 2^(h*slots F)

noncomputable def quotientCount (F : CNF (Fin n)) (h : ℕ) := Nat.card (Ensemble F h)/2^h

theorem total_records (F : CNF (Fin n)) (h : ℕ) :
    Nat.card (Ensemble F h)=2^h*∑a : Fin n→Bool,(radix F h)^(EqualityChainCut.violations F a) := by
  classical
  rw [Ensemble,Nat.card_sigma,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [program_records]
  simp only [Replica,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,pow_add,pow_one,radix,pow_mul]

theorem quotient_count (F : CNF (Fin n)) (h : ℕ) :
    quotientCount F h=∑a : Fin n→Bool,(radix F h)^(EqualityChainCut.violations F a) := by
  rw [quotientCount,total_records,Nat.mul_div_right _ (by positivity)]

theorem quotient_factor (F : CNF (Fin n)) (h : ℕ) :
    Nat.card (Ensemble F h)=2^h*quotientCount F h := by rw [total_records,quotient_count]

def modelCount (F : CNF (Fin n)) := Fintype.card (ParsimoniousCNF.Models F)

/-- No promise about the number of models is needed for the congruence. -/
theorem residue (F : CNF (Fin n)) (h : ℕ) : quotientCount F h ≡ modelCount F [MOD radix F h] := by
  classical
  let R:=radix F h
  have term (a : Fin n→Bool) : R^(EqualityChainCut.violations F a) ≡
      (if F.eval a then 1 else 0) [MOD R] := by
    by_cases ok : F.eval a=true
    · have zero : EqualityChainCut.violations F a=0 := (HotReadout.violations_zero F a).2 ok
      rw [if_pos ok,zero]
      rfl
    · rw [if_neg ok]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self R (fun h=>ok ((HotReadout.violations_zero F a).1 h)))
  have terms (t : Finset (Fin n→Bool)) :
      (∑a∈t,R^(EqualityChainCut.violations F a)) ≡
        (∑a∈t,if F.eval a then 1 else 0) [MOD R] := by
    induction t using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; rfl
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha,Finset.sum_insert ha]
      exact (term a).add ih
  simpa only [quotient_count,modelCount,ParsimoniousCNF.Models,Fintype.card_subtype,Finset.card_filter,R] using
    terms Finset.univ

theorem models_le (F : CNF (Fin n)) : modelCount F≤2^n := by
  simpa [modelCount,ParsimoniousCNF.Models] using
    Fintype.card_subtype_le (fun a : Fin n→Bool=>F.eval a=true)

/-- n+1 copies suffice even for an empty CNF with all 2^n assignments
satisfying it. The input to this decoder is an exact joint count. -/
theorem models_from_records (F : CNF (Fin n)) :
    (Nat.card (Ensemble F (n+1))/2^(n+1)) % radix F (n+1)=modelCount F := by
  have s : 0<slots F := by have := (slot_prime F).two_le; omega
  have lo : n<(n+1)*slots F := by
    have h := Nat.le_mul_of_pos_right (n+1) s
    omega
  have nowrap : modelCount F<radix F (n+1) :=
    (models_le F).trans_lt (Nat.pow_lt_pow_right (by decide) lo)
  exact Eq.trans (residue F (n+1)) (Nat.mod_eq_of_lt nowrap)

end PhysicalPnp.TourSwitchClauseRouter
