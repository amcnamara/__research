import Std

/-! The local incidence inequality used by the toroidal exact-cover relaxation. -/
namespace OddCooccurrenceCorners

variable {α : Type} [DecidableEq α]

private theorem split_distinct (xs ys : List α) (distinct : xs.Nodup)
    (included : ∀ x ∈ xs, x ∈ ys) : ∃ extra, ys.Perm (xs ++ extra) := by
  induction xs generalizing ys with
  | nil => exact ⟨ys, by simp⟩
  | cons x xs ih =>
    have split := List.nodup_cons.mp distinct
    have hit := included x (by simp)
    obtain ⟨extra, rest⟩ := ih (ys.erase x) split.2 (by
      intro y hy
      have ne : y ≠ x := by intro eq; exact split.1 (eq ▸ hy)
      exact (List.mem_erase_of_ne ne).2 (included y (by simp [hy])))
    exact ⟨extra, (List.perm_cons_erase hit).trans (rest.cons x)⟩

def doubled : List α → List α
  | [] => []
  | p :: ps => p :: p :: doubled ps

private theorem doubled_count (x : α) (ps : List α) :
    (doubled ps).count x = 2 * ps.count x := by
  induction ps with
  | nil => simp [doubled]
  | cons p ps ih =>
    by_cases h : p = x
    · subst p; simp [doubled, ih]; omega
    · simp [doubled, h, ih]

/-- The five old corners regroup the other clause entries at a set vertex. A square
contributes two copies of one other set. Every odd co-occurring label must therefore
occupy a slot at a nonsquare corner. Multiplicities in the residual slots are unrestricted. -/
theorem odd_neighbors_le_twice_nonsquares (entries squares residual odd : List α)
    (regroup : entries.Perm (doubled squares ++ residual))
    (distinct : odd.Nodup) (oddCount : ∀ x ∈ odd, entries.count x % 2 = 1)
    (h : Nat) (slots : residual.length = 2*h) : odd.length ≤ 2*h := by
  rw [← slots]
  obtain ⟨extra, partition⟩ := split_distinct odd residual distinct (by
    intro x hx
    apply List.count_pos_iff.mp
    have count := regroup.count_eq x
    rw [List.count_append, doubled_count] at count
    have parity := oddCount x hx
    omega)
  have sizes := partition.length_eq
  simp only [List.length_append] at sizes
  omega

/-- At toroidal equality every false label occurs in exactly one residual slot. -/
theorem all_false_slots_once (labels slots : List α) (distinct : labels.Nodup)
    (included : ∀ x ∈ labels, x ∈ slots) (same : labels.length = slots.length) :
    slots.Perm labels := by
  obtain ⟨extra, partition⟩ := split_distinct labels slots distinct included
  have sizes := partition.length_eq
  simp only [List.length_append] at sizes
  have empty : extra.length = 0 := by omega
  simpa [List.length_eq_zero_iff.mp empty] using partition

/-- Deficient face boundaries, saturated octagons and undetected saturated hexagons. -/
theorem missing_boundary (budget deficit excess irregular octagons hexagons : Nat)
    (balance : excess + 2*deficit = 2*budget)
    (deficient : irregular ≤ 6*deficit)
    (repeatedOct : 4*octagons ≤ 2*excess)
    (twoBad : 2*hexagons ≤ 2*excess + irregular) :
    irregular + 4*octagons + 3*hexagons ≤ 15*budget := by
  omega

end OddCooccurrenceCorners
