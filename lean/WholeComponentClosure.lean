import Std.Tactic

/-! Incidence accounting for growing the closure of a query on whole exterior components. -/
namespace WholeComponentClosure

def shared (n : Nat) : Nat := if 2 ≤ n then n else 0

/-- Disjoint pairings of the incident components pay for at least one third of all shared contacts. -/
theorem matchedContacts (counts : List Nat) :
    (counts.map shared).sum ≤ 3 * (counts.map (· / 2)).sum := by
  induction counts with
  | nil => decide
  | cons n ns ih =>
    have localBound : shared n ≤ 3*(n/2) := by unfold shared; split <;> omega
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    omega

private theorem needSum (xs : List (Nat × Nat)) (h : Nat)
    (need : ∀ e ∈ xs, h ≤ e.1 + e.2) :
    h*xs.length ≤ (xs.map Prod.fst).sum + (xs.map Prod.snd).sum := by
  induction xs with
  | nil => simp
  | cons e xs ih =>
    have first := need e (List.mem_cons_self ..)
    have rest := ih (fun x hx => need x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

private theorem smallSum (xs : List (Nat × Nat)) (h : Nat)
    (small : ∀ e ∈ xs, 2*e.2 ≤ h) :
    2*(xs.map Prod.snd).sum ≤ h*xs.length := by
  induction xs with
  | nil => simp
  | cons e xs ih =>
    have first := small e (List.mem_cons_self ..)
    have rest := ih (fun x hx => small x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ, Nat.mul_add]
    omega

/-- If every remaining component needs h contacts and few incidences are shared internally,
some component already meets the known boundary on at least half of h distinct pivots. -/
theorem findForcedComponent (xs : List (Nat × Nat)) (h : Nat)
    (nonempty : 0 < xs.length) (positive : 0 < h)
    (need : ∀ e ∈ xs, h ≤ e.1 + e.2)
    (sparse : 4*(xs.map Prod.fst).sum ≤ h*xs.length) :
    ∃ e ∈ xs, h ≤ 2*e.2 := by
  apply Classical.byContradiction
  intro no
  have small : ∀ e ∈ xs, 2*e.2 ≤ h := by
    intro e he
    by_cases enough : h ≤ 2*e.2
    · exact False.elim (no ⟨e, he, enough⟩)
    · omega
  have total := needSum xs h need
  have outside := smallSum xs h small
  have mass := Nat.mul_pos positive nonempty
  omega

end WholeComponentClosure
