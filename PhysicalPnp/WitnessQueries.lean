import PhysicalPnp.Capacity
import PhysicalPnp.Transmission

/-! Exact decision from adaptively chosen witness tests, with the formula hidden. -/

namespace PhysicalPnp.WitnessQueries

open Capacity (Reader)

/-- The addresses visited if every candidate fails. -/
private def misses {A : Type} : {t : ℕ} → Reader A t → List A
  | _, .done _ => []
  | _, .probe i next => i :: misses (next false)

private theorem misses_length {A : Type} {t : ℕ} (r : Reader A t) : (misses r).length = t := by
  induction r with
  | done => rfl
  | probe i next ih => simp [misses, ih]

private theorem same_on_misses {A : Type} {t : ℕ} (r : Reader A t) (memory : A → Bool)
    (h : ∀ a ∈ misses r, memory a = false) : r.eval memory = r.eval (fun _ => false) := by
  induction r with
  | done => rfl
  | probe i next ih =>
    have here : memory i = false := h i (List.mem_cons_self ..)
    simp only [Reader.eval, here]
    exact ih false (fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- A deterministic adaptive observer distinguishing all-miss from any single hit
must query every possible address along its all-miss path. -/
theorem chosen_witness_bound {A : Type} [Fintype A] [DecidableEq A] {t : ℕ} (r : Reader A t)
    (reject : r.eval (fun _ => false) = false)
    (detect : ∀ a : A, r.eval (fun i => decide (i = a)) = true) : Fintype.card A ≤ t := by
  have covers : Finset.univ ⊆ (misses r).toFinset := by
    intro a _
    by_contra absent
    have same := same_on_misses r (fun i => decide (i = a)) (fun i hi => by
      have ne : i ≠ a := fun eq => absent (List.mem_toFinset.mpr (eq ▸ hi))
      simp [ne])
    simp [reject, detect] at same
  calc
    Fintype.card A ≤ (misses r).toFinset.card := by simpa using Finset.card_le_card covers
    _ ≤ (misses r).length := List.toFinset_card_le _
    _ = t := misses_length r

/-- Even the contradiction and the n-unit-clause formulas pinning a single assignment
force exhaustive queries when the only formula-dependent response is a verdict on the
chosen assignment. The queries may be selected adaptively from all previous answers. -/
theorem cnf_chosen_witness_bound {n t : ℕ} (r : Reader (Transmission.Word n) t)
    (correct : ∀ f : Transmission.CNF n,
      r.eval (fun a => (Transmission.inspect a f).1) = true ↔ Transmission.Satisfiable f) :
    2 ^ n ≤ t := by
  have count : Fintype.card (Transmission.Word n) = 2 ^ n := by
    simp [Transmission.Word, Fintype.card_fun]
  rw [← count]
  apply chosen_witness_bound r
  · have h := correct [[]]
    simpa [Transmission.inspect, Transmission.inspectClause, Transmission.Satisfiable,
      Transmission.Models, Transmission.Holds] using h
  · intro a
    have score (i : Transmission.Word n) :
        (Transmission.inspect i (Transmission.pins a)).1 = decide (i = a) := by
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq] using
        ((Transmission.inspect_pinned i _).1.trans (Transmission.pinned_sat_iff _ i)).trans
          Transmission.models_pins_iff
    have yes : Transmission.Satisfiable (Transmission.pins a) :=
      ⟨a, Transmission.models_pins_iff.mpr rfl⟩
    simpa only [score] using (correct _).mpr yes

end PhysicalPnp.WitnessQueries
