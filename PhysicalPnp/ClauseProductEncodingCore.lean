import PhysicalPnp.EqualityChainCutEnergy
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A clause satisfied at a reference word can fail only when at least one
particular reference bit flips. These bounds depend only on the one-site
error probabilities and therefore also cover correlated preparation errors. -/

namespace PhysicalPnp.ClauseProductEncoding

open Std.Sat
open LocalReferenceSpin (Formula)
open EqualityChainCut (violations)

abbrev Word (n : ℕ) := Fin n→Bool

def mismatch (μ : Word n→ℚ) (w : Word n) (i : Fin n) : ℚ :=
  ∑ a,μ a*(if a i=w i then 0 else 1)

def missed (μ : Word n→ℚ) (c : CNF.Clause (Fin n)) : ℚ :=
  ∑ a,μ a*(if c.eval a then 0 else 1)

def expected (μ : Word n→ℚ) (F : Formula n) : ℚ :=
  ∑ a,μ a*(violations F a:ℚ)

def passMass (μ : Word n→ℚ) (F : Formula n) : ℚ :=
  ∑ a,if F.eval a then μ a else 0

theorem clause_witness (c : CNF.Clause (Fin n)) (w : Word n) (h : c.eval w=true) :
    ∃ i,(i,w i)∈c := by
  obtain ⟨⟨i,v⟩,mem,seen⟩ := List.any_eq_true.mp h
  change (w i==v)=true at seen
  exact ⟨i,by simpa only [beq_iff_eq.mp seen] using mem⟩

theorem satisfied_by_port {c : CNF.Clause (Fin n)} {i : Fin n} {v : Bool} (mem : (i,v)∈c)
    (a : Word n) (matchBit : a i=v) : c.eval a=true :=
  List.any_eq_true.mpr ⟨(i,v),mem,by simpa using matchBit⟩

theorem missed_le_port (μ : Word n→ℚ) (pos : ∀ a,0≤μ a) (w : Word n)
    (c : CNF.Clause (Fin n)) (i : Fin n) (mem : (i,w i)∈c) :
    missed μ c≤mismatch μ w i := by
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (pos a)
  by_cases same : a i=w i
  · simp [same,satisfied_by_port mem a same]
  · cases hc : c.eval a <;> simp [hc,same]

private theorem expected_cons (μ : Word n→ℚ) (c : CNF.Clause (Fin n)) (F : Formula n) :
    expected μ (c::F)=missed μ c+expected μ F := by
  unfold expected missed
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  cases h : c.eval a <;> simp [violations,h,mul_add,add_comm]

/-- The mass need not factor. A normalized mass gives the usual expected
number of failed clauses. Clause multiplicities count separately. -/
theorem correlated_bound (F : Formula n) (w : Word n) (sat : F.eval w=true) (μ : Word n→ℚ)
    (pos : ∀ a,0≤μ a) (ε : ℚ) (calibrated : ∀ i,mismatch μ w i≤ε) :
    expected μ F≤F.length*ε := by
  induction F with
  | nil => simp [expected,violations]
  | cons c F ih =>
    obtain ⟨hit,rest⟩ := Bool.and_eq_true_iff.mp sat
    obtain ⟨i,mem⟩ := clause_witness c w hit
    have one := (missed_le_port μ pos w c i mem).trans (calibrated i)
    rw [expected_cons,List.length_cons,Nat.cast_add_one,add_mul,one_mul]
    linarith [ih rest]

/-- A proposal on the canonical assignments has success probability at least
one minus its mean violation count. -/
theorem pass_ge (F : Formula n) (μ : Word n→ℚ) (pos : ∀ a,0≤μ a) (norm : ∑ a,μ a=1) :
    1-expected μ F≤passMass μ F := by
  rw [sub_le_iff_le_add,← norm,expected,passMass,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  cases ok : F.eval a with
  | true => simp [ok,mul_nonneg (pos a) (Nat.cast_nonneg _)]
  | false =>
    have h : violations F a≠0 := by
      intro zero
      have := (HotReadout.violations_zero F a).mp zero
      simp [ok] at this
    have one : (1:ℚ)≤violations F a := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero h)
    simpa [ok] using mul_le_mul_of_nonneg_left one (pos a)

end PhysicalPnp.ClauseProductEncoding
