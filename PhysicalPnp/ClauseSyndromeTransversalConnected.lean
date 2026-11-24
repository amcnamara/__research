import PhysicalPnp.ClauseSyndromeTransversal
import PhysicalPnp.ClauseSyndromeTransversalComponents
import PhysicalPnp.ClauseSyndromeIndependentWork

/-! For a connected board of public column labels, one Gaussian coefficient
word followed by one polynomial matching decoder suffices on every target.
The full label set can be requested by that Gaussian writer only when the
dictionary is independent. -/
namespace PhysicalPnp.ClauseSyndrome.Transversal

open Independent (basis axisCells coordinates mix Free recognized check)
open scoped symmDiff

private theorem all_retained (xs : List (Signal r)) (bs : List Bool)
    (all_ : Independent.positions xs.length bs=Finset.univ) : retained xs bs=xs := by
  induction xs generalizing bs with
  | nil => rfl
  | cons a xs ih =>
    have top : (0 : Fin (xs.length+1))∈Independent.positions (xs.length+1) bs :=
      all_ ▸ Finset.mem_univ _
    cases bs with
    | nil => simp [Independent.positions] at top
    | cons b bs =>
      have on : b=true := by simpa [Independent.positions] using top
      have tail : Independent.positions xs.length bs=Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro i
        rw [←Independent.tail_positions xs.length b bs,Independent.mem_tail]
        exact all_ ▸ Finset.mem_univ _
      simp [on,retained,ih bs tail]

theorem full_only_independent (xs : List (Signal r)) (t : Signal r)
    (all_ : Independent.targetFor xs t=some Finset.univ) : Free xs := by
  obtain ⟨bs,hit,full⟩ := Option.map_eq_some_iff.mp all_
  simpa only [all_retained xs bs full] using chosen_free xs t bs hit

theorem dictionary_span (cs : List (Cell r)) : span (basis cs)=span (columns cs) := by
  apply Finset.Subset.antisymm
  · exact span_le (fun c hc=>generator _ _ ((Independent.mem_basis ..).mp hc).1)
  · apply span_le
    intro c hc
    by_cases z : c=∅
    · simp [z]
    · exact generator _ _ ((Independent.mem_basis ..).mpr ⟨hc,z⟩)

def Enough (cs : List (Cell r)) : Prop :=
  (basis cs).length≤(neighborhood (axisCells cs) Finset.univ).card

/-- The target that requires every distinct nonzero label when their signals
are independent. -/
def allLabels (cs : List (Cell r)) := mix (basis cs) Finset.univ

/-- The parser's existing Gaussian choice followed by actual flow-based
self-reduction, with the independence guard removed. -/
def solve (cs : List (Cell r)) (t : Signal r) :=
  Independent.solveWith (basis cs) cs t

theorem solve_sound (cs : List (Cell r)) (t : Signal r) (ks : List Choice)
    (ok : solve cs t=some ks) : reading cs ks=some t := by
  obtain ⟨u,found,hit⟩ := Option.bind_eq_some_iff.mp ok
  have yes := Axis.sound _ _ _ hit
  rw [←Independent.replay,show reading (axisCells cs) ks=some u from yes]
  exact congrArg some (Independent.target_sound _ _ _ found)

theorem connected_solve (cs : List (Cell r)) (joined : Cohesive (axisCells cs)) (t : Signal r) :
    (solve cs t).isSome=true ↔ t∈outputs cs := by
  constructor
  · rintro live
    obtain ⟨ks,ok⟩:=Option.isSome_iff_exists.mp live
    exact (reachable ..).mpr ⟨ks,solve_sound _ _ _ ok⟩
  · intro live
    cases found : coordinates cs t with
    | none => exact (Independent.outside _ _ found live).elim
    | some u =>
      change Independent.targetFor (basis cs) t=some u at found
      simp only [solve,Independent.solveWith,found,Option.bind_some]
      apply (Axis.complete _ (Independent.aligned cs) u).mpr
      by_cases full : u=Finset.univ
      · subst u
        have free := full_only_independent _ _ found
        exact (Independent.unique_target cs ((Independent.check_iff _).mpr free) t _ found).mp live
      · exact (Axis.matching_iff _ (Independent.aligned cs) _).mpr
          ((connected_matching _ (Independent.aligned cs) joined u).mpr (Or.inl full))

/-- All in-span signals are reachable except for one explicit signal when
all labels are independent and too few distinct cells service the full set. -/
theorem connected_outputs (cs : List (Cell r)) (joined : Cohesive (axisCells cs)) (t : Signal r) :
    t∈outputs cs ↔ t∈span (columns cs) ∧
      (¬Free (basis cs) ∨ Enough cs ∨ t≠allLabels cs) := by
  constructor
  · intro hit
    refine ⟨outputs_span _ hit,?_⟩
    by_cases free : Free (basis cs)
    · right
      by_cases different : t=allLabels cs
      · left
        obtain ⟨u,eq,match_⟩ := (Independent.fiber_matching cs t).mp hit
        have same := Independent.mix_injective _ free (eq.trans different)
        change u=Finset.univ at same
        subst u
        exact ((connected_matching _ (Independent.aligned cs) joined _).mp match_).resolve_left (not_not_intro rfl)
      · exact Or.inr different
    · exact Or.inl free
  · rintro ⟨inside,allowed⟩
    rw [←dictionary_span] at inside
    obtain ⟨u,found⟩ := Option.isSome_iff_exists.mp ((Independent.target_possible _ _).mpr inside)
    have eq := Independent.target_sound _ _ _ found
    apply (Independent.fiber_matching cs t).mpr ⟨u,eq,?_⟩
    apply (connected_matching _ (Independent.aligned cs) joined u).mpr
    by_cases full : u=Finset.univ
    · right
      subst u
      exact (allowed.resolve_left (not_not_intro (full_only_independent _ _ found))).resolve_right
        (not_not_intro eq.symm)
    · exact Or.inl full

/-- Bound the actual Gaussian and flow operations used by the unguarded route.
The flow phase is reached iff the target has a Gaussian coefficient word. -/
theorem work (cs : List (Cell r)) (t : Signal r) (u : Signal (basis cs).length) :
    (Independent.chooseWork (basis cs) t).tests=(basis cs).length ∧
    (Independent.chooseWork (basis cs) t).updates≤(2*cs.length)^3 ∧
    (Axis.report (axisCells cs) u).trials≤2*cs.length ∧
    (Axis.report (axisCells cs) u).probes≤2*cs.length*Axis.probeCap (basis cs).length cs.length := by
  have a := Independent.choose_budget (basis cs) t
  have b := Independent.polynomial cs t u
  exact ⟨a.2.1,a.2.2.trans (Nat.pow_le_pow_left (Independent.basis_length cs) _),b.2.2⟩

end PhysicalPnp.ClauseSyndrome.Transversal
