import PhysicalPnp.VerifierMaskPropagation

/-! Meter the row visits and literal tests of the sequential unit solver.
These are comparisons of parsed binary names, not single-head tape steps. -/
namespace PhysicalPnp.VerifierMaskPropagation

open Std.Sat

def literals (F : CNF ℕ) := (F.map List.length).sum

private def unitVisits : CNF ℕ → ℕ
  | [] => 0
  | [_] :: _ => 1
  | _ :: cs => 1 + unitVisits cs

private def comparisons (l : Lit) : List Lit → ℕ
  | [] => 0
  | k :: ks => 1 + if k=l then 0 else comparisons l ks

private def reduceVisits (l : Lit) : CNF ℕ → ℕ
  | [] => 0
  | c :: cs => 1 + comparisons l c + (if c.contains l then 0 else 1+c.length) + reduceVisits l cs

/-- Each call costs one, as does every inspected row in the unit scan.
The two passes of residual construction charge each row visit, each
membership comparison and each index comparison on retained rows. -/
def visits : ℕ → CNF ℕ → ℕ
  | _, [] => 1
  | 0, _ :: _ => 1
  | t+1, c :: cs => 1 + unitVisits (c :: cs) +
    match firstUnit (c :: cs) with
    | none => 0
    | some l => reduceVisits l (c :: cs) + visits t (residual (c :: cs) l)

private theorem unit_le (F : CNF ℕ) : unitVisits F ≤ F.length := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    rcases c with _ | ⟨k,tail⟩
    · simp only [unitVisits,List.length_cons]; omega
    · cases tail <;> simp [unitVisits]
      omega

private theorem comparisons_le (l : Lit) (c : List Lit) : comparisons l c ≤ c.length := by
  induction c with
  | nil => rfl
  | cons k ks ih =>
    by_cases h : k=l <;> simp [comparisons,h]
    omega

private theorem reduce_le (l : Lit) (F : CNF ℕ) : reduceVisits l F ≤ 2*F.length+2*literals F := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    have h := comparisons_le l c
    by_cases yes : l ∈ c <;> simp [reduceVisits,literals,yes] at ih ⊢ <;> omega

theorem residual_literals (F : CNF ℕ) (l : Lit) : literals (residual F l) ≤ literals F := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    have width := List.length_filter_le (fun k : Lit => k.1 != l.1) c
    by_cases hit : l ∈ c
    · have eq : residual (c::cs) l=residual cs l := by simp [residual,List.filter_cons,hit]
      rw [eq]
      exact ih.trans (Nat.le_add_left _ c.length)
    · have eq : residual (c::cs) l=(c.filter (fun k => k.1 != l.1)) :: residual cs l := by
        simp [residual,List.filter_cons,hit]
      rw [eq]
      exact Nat.add_le_add width ih

/-- A worst-case bound on the actual parsed unit and reduction scans, also
when the formula is unsatisfiable or propagation stops without a unit. -/
theorem visits_le (t : ℕ) (F : CNF ℕ) :
    visits t F ≤ (t+1)*(3*(F.length+1)+2*literals F) := by
  induction t generalizing F with
  | zero => cases F <;> simp [visits] <;> omega
  | succ t ih =>
    cases F with
    | nil => simp [visits,literals]; omega
    | cons c cs =>
      let F := c::cs
      have unitBound := unit_le F
      change 1 + unitVisits F + _ ≤ (t+1+1)*(3*(F.length+1)+2*literals F)
      rw [Nat.succ_mul]
      cases h : firstUnit F with
      | none => simp only; omega
      | some l =>
        have short := residual_shorter h
        have narrow := residual_literals F l
        have rec := (ih (residual F l)).trans (Nat.mul_le_mul_left (t+1)
          (show 3*((residual F l).length+1)+2*literals (residual F l) ≤ 3*(F.length+1)+2*literals F by omega))
        have reduceBound := reduce_le l F
        change 1+unitVisits F+(reduceVisits l F+visits t (residual F l)) ≤ _
        omega

/-- Bound the scan count by the length of the original spelling, including
redundant digits. No allocation scales with the largest numeric name. -/
theorem raw_visits {x : Word} {F : CNF ℕ} (h : HistoryCNF.parse x=some F) :
    visits F.length F ≤ (x.length+1)*(3*(x.length+1)+2*x.length) := by
  have packed : SpectralRawFormula.parse x=some (SpectralRawFormula.pack F) := by
    simp [SpectralRawFormula.parse,h]
  have budget := (SpectralRawFormula.parse_budget _ _ packed).2
  rw [SpectralRawFormula.clause_shape] at budget
  change 1+2*(List.map _ F).length+3*literals F ≤ x.length at budget
  rw [List.length_map] at budget
  apply (visits_le ..).trans
  exact Nat.mul_le_mul (by omega) (by omega)

end PhysicalPnp.VerifierMaskPropagation
