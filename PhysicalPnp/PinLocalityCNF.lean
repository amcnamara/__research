import PhysicalPnp.PinLocality
import PhysicalPnp.IsingPinnedFeasibility

/-!
The center and its immediate Hamming neighbors can be separated using two
explicit, polynomial-size CNFs. Each CNF is compiled once and then queried
only through its word-coordinate clamp ports. Access to the formula's public
literal records would give the observer additional information.
-/

namespace PhysicalPnp.PinLocalityCNF

open Std.Sat
open LocalReferenceSpin (Formula)
open PinLocality (neighbors ball toggle mask Clamp)

/-- Forbid two distinct bits simultaneously disagreeing with the center. -/
def radius (x : Transmission.Word d) : Formula d := LocalCNF.each fun i => LocalCNF.each fun j =>
  if i < j then [[(i,x i), (j,x j)]] else []

def shell (x : Transmission.Word d) : Formula d := Transmission.block x :: radius x

private theorem one_mismatch (x y : Transmission.Word d) :
    y ∈ ball x ↔ ∀ i j, y i ≠ x i → y j ≠ x j → i = j := by
  constructor
  · intro hy i j diffI diffJ
    rcases Finset.mem_insert.mp hy with rfl | nh
    · exact (diffI rfl).elim
    obtain ⟨k,rfl⟩ := (PinLocality.mem_neighbors x y).mp nh
    have site (t : Fin d) (ht : toggle k x t ≠ x t) : t = k := by
      by_contra ne
      exact ht (Function.update_of_ne ne _ _)
    exact (site i diffI).trans (site j diffJ).symm
  · intro unique
    by_cases same : y = x
    · exact Finset.mem_insert.mpr (.inl same)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp same
    refine Finset.mem_insert.mpr (.inr ((PinLocality.mem_neighbors _ _).mpr ⟨i,?_⟩))
    funext j
    by_cases eq : j = i
    · subst j
      simpa [toggle] using (Bool.eq_not_of_ne hi).symm
    · have hj : y j = x j := by
        by_contra ne
        exact eq (unique j i ne hi)
      simpa [toggle, PinningOrder.flip, Function.update_of_ne eq] using hj.symm

theorem radius_spec (x y : Transmission.Word d) : (radius x).eval y = true ↔ y ∈ ball x := by
  simp only [radius, LocalCNF.eval_each, one_mismatch]
  constructor
  · intro ok i j hi hj
    rcases lt_trichotomy i j with lt|eq|gt
    · simpa [lt,hi,hj] using ok i j
    · exact eq
    · simpa [gt,hi,hj] using ok j i
  · intro ok i j
    by_cases lt : i < j
    · by_cases hi : y i = x i
      · simp [lt,hi]
      · have hj : y j = x j := by
          by_contra diff
          exact lt.ne (ok i j hi diff)
        simp [lt,hj]
    · simp [lt]

private theorem exclude (x y : Transmission.Word d) : CNF.Clause.eval y (Transmission.block x) = true ↔ y ≠ x := by
  rw [← Transmission.holds_block_iff]
  simp [CNF.Clause.eval, Transmission.Holds]

theorem shell_spec (x y : Transmission.Word d) : (shell x).eval y = true ↔ y ∈ neighbors x := by
  simp only [shell, CNF.eval_cons, Bool.and_eq_true, exclude, radius_spec, ball, Finset.mem_insert]
  constructor
  · exact fun h => h.2.resolve_left h.1
  · intro h
    exact ⟨fun eq => PinLocality.center_absent x (eq ▸ h),.inr h⟩

theorem radius_records (x : Transmission.Word d) : LocalCNF.records (radius x) ≤ d*(d*3) := by
  apply LocalCNF.records_each
  intro i
  apply LocalCNF.records_each
  intro j
  split <;> simp [LocalCNF.records]

theorem shell_records (x : Transmission.Word d) : LocalCNF.records (shell x) ≤ (1+d)+d*(d*3) := by
  simpa [LocalCNF.records, shell, Transmission.block] using
    Nat.add_le_add_left (radius_records x) (1+d)

/-- At width at least two a tautological first clause can have the very same
length as the clause excluding the center. -/
def tautology (d : ℕ) : CNF.Clause (Fin (d+2)) :=
  List.ofFn fun j : Fin (d+2) => (0, decide (j.val = 0))

private theorem taut_true (a : Transmission.Word (d+2)) : (tautology d).eval a = true := by
  simp only [tautology, CNF.Clause.eval, List.any_eq_true, List.mem_ofFn, beq_iff_eq]
  cases h : a 0
  · exact ⟨(0,false), ⟨1,by simp⟩, h⟩
  · exact ⟨(0,true), ⟨0,by simp⟩, h⟩

def padded (x : Transmission.Word (d+2)) : Formula (d+2) := tautology d :: radius x

theorem padded_spec (x y : Transmission.Word (d+2)) : (padded x).eval y = true ↔ y ∈ ball x := by
  simp [padded, taut_true, radius_spec]

theorem same_clause_lengths (x : Transmission.Word (d+2)) :
    (padded x).map List.length = (shell x).map List.length := by
  simp [padded, shell, tautology, Transmission.block]

def models (F : Formula d) : Finset (Transmission.Word d) := Finset.univ.filter fun a => F.eval a = true

theorem models_radius (x : Transmission.Word d) : models (radius x) = ball x := by
  ext y
  simp [models, radius_spec]

theorem models_shell (x : Transmission.Word d) : models (shell x) = neighbors x := by
  ext y
  simp [models, shell_spec]

theorem models_padded (x : Transmission.Word (d+2)) : models (padded x) = ball x := by
  ext y
  simp [models, padded_spec]

/-- Positive replies from the existing physical feasibility experiment. -/
def physicalAnswers (Q : Fin k → Clamp d) (F : Formula d) : Finset (Fin k) :=
  Finset.univ.filter fun i => IsingPinnedFeasibility.query F (Q i)

theorem query_table (Q : Fin k → Clamp d) (F : Formula d) :
    physicalAnswers Q F = PinBatchSearch.answers (fun i => mask (Q i)) (models F) := by
  ext i
  simp only [physicalAnswers, Finset.mem_filter, Finset.mem_univ, true_and,
    IsingPinnedFeasibility.query_iff, PinBatchSearch.mem_answers, Finset.Nonempty,
    Finset.mem_inter, models, PinLocality.mem_mask]
  constructor
  · rintro ⟨⟨a,ha⟩,hp⟩
    exact ⟨a,ha,hp⟩
  · rintro ⟨a,ha,hp⟩
    exact ⟨⟨a,ha⟩,hp⟩

/-- These small raw formulas alone force the full exponential batch on a
decoder whose only input is the fixed clamp-answer table. Even the ordered
list of clause lengths agrees between the two alternatives at each center. -/
theorem physical_lower (Q : Fin k → Clamp (d+2)) (read : Finset (Fin k) → Finset (Transmission.Word (d+2)))
    (okShell : ∀ x, read (physicalAnswers Q (shell x)) = neighbors x)
    (okBall : ∀ x, read (physicalAnswers Q (padded x)) = ball x) : 2^(d+2) ≤ k := by
  apply PinLocality.pair_lower (fun i => mask (Q i)) (fun i => PinLocality.cubical_mask _)
  intro x eq
  have left := okShell x
  have right := okBall x
  rw [query_table, models_shell] at left
  rw [query_table, models_padded] at right
  have same := left.symm.trans ((congrArg read eq).trans right)
  exact PinLocality.center_absent x (same.symm ▸ Finset.mem_insert_self x (neighbors x))

end PhysicalPnp.PinLocalityCNF
