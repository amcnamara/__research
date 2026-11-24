import PhysicalPnp.ClauseLinearTwoProbe
import PhysicalPnp.ClauseImplicationTriangles
import PhysicalPnp.ClauseEqualityQuotient

/-! A physical feasibility experiment as a rule for reading public clauses.
If both unequal settings of a pair have impossible conditioned binary
systems, every full model equates the two names. All equalities entailed by
any original binary subsystem are found, even for long implication paths. -/

namespace PhysicalPnp.ClauseQuotientCoverSearch

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClausePairBlindRestriction (restrict)
open ClauseLinearTwoProbe (impossible Feasible residual)
open ClauseImplicationTriangles (arcs)
open private forces from PhysicalPnp.ClauseImplicationTriangles

def paired (F : Formula n) (i j : Fin n) :=
  impossible F i false j true && impossible F i true j false

def pairs (n : ℕ) : List (Fin n×Fin n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).map (i,·)

def ties (F : Formula n) : List (Fin n×Fin n) :=
  (pairs n).filter (fun p=>paired F p.1 p.2)

theorem pair_count (n : ℕ) : (pairs n).length=n*n := by
  simp [pairs,List.length_flatMap]

theorem mem_ties (F : Formula n) (i j : Fin n) :
    (i,j) ∈ ties F ↔ impossible F i false j true=true ∧ impossible F i true j false=true := by
  simp [ties,pairs,paired]

theorem entailed (F : Formula n) (x : Fin n→Bool) (sat : F.eval x=true) :
    ClauseEqualityQuotient.Agrees (ties F) x := by
  intro i j mem
  obtain ⟨p,q⟩ := (mem_ties F i j).mp mem
  cases hi : x i <;> cases hj : x j <;> try rfl
  · exact (ClauseLinearTwoProbe.sound F _ _ _ _ p ⟨x,sat,hi,hj⟩).elim
  · exact (ClauseLinearTwoProbe.sound F _ _ _ _ q ⟨x,sat,hi,hj⟩).elim

private theorem narrow_restrict (R : Formula n) (i : Fin n) (b : Bool) (width : ∀c∈R,c.length≤2) :
    ∀c∈restrict R i b,c.length≤2 := by
  intro c member
  obtain ⟨d,orig,kept⟩ := List.mem_filterMap.mp member
  unfold ClausePairBlindRestriction.row at kept
  split at kept
  · contradiction
  · cases kept
    exact (List.length_filter_le ..).trans (width d orig)

theorem binary_satisfied {F R : Formula n} (sub : R⊆F) (width : ∀c∈R,c.length≤2)
    (h : Feasible F i a j b x) : R.eval x=true := by
  obtain ⟨hi,hj,ok⟩ := h
  have passes : (residual R i a j b).eval x=true := by
    apply List.all_eq_true.mpr
    intro c hc
    exact ok c (ClausePairBlindRestriction.subset _ _ (ClausePairBlindRestriction.subset _ _ sub i a) j b hc)
      (narrow_restrict _ j b (narrow_restrict R i a width) c hc)
  simpa only [ClauseLinearTwoProbe.residual,ClausePairBlindRestriction.eval_restrict,←hj,Function.update_eq_self,
    ←hi] using passes

theorem binary_entails {F R : Formula n} (sub : R⊆F) (width : ∀c∈R,c.length≤2) (i j : Fin n)
    (forcesEq : ∀x,R.eval x=true → x i=x j) : (i,j) ∈ ties F := by
  apply (mem_ties F i j).mpr
  constructor <;> apply (ClauseLinearTwoProbe.impossible_iff ..).mpr <;> rintro ⟨x,h⟩
  · have eq := forcesEq x (binary_satisfied sub width h)
    rw [h.1,h.2.1] at eq
    contradiction
  · have eq := forcesEq x (binary_satisfied sub width h)
    rw [h.1,h.2.1] at eq
    contradiction

theorem reciprocal (F : Formula n) (i j : Fin n) (forward : (i,j)∈arcs F)
    (back : (j,i)∈arcs F) : (i,j)∈ties F := by
  let R := F.filter (fun c=>decide (c.length≤2))
  have keep (a b : Fin n) (edge : (a,b)∈arcs F) : (a,b)∈arcs R := by
    rw [ClauseImplicationTriangles.mem_arcs] at edge ⊢
    rcases edge with pos|neg
    · exact Or.inl (List.mem_filter.mpr ⟨pos,rfl⟩)
    · exact Or.inr (List.mem_filter.mpr ⟨neg,rfl⟩)
  apply binary_entails (R:=R) (fun _ mem=>(List.mem_filter.mp mem).1)
    (fun _ mem=>of_decide_eq_true (List.mem_filter.mp mem).2) i j
  intro x sat
  apply Bool.eq_iff_iff.mpr
  exact ⟨forces R x sat i j (keep i j forward), forces R x sat j i (keep j i back)⟩

/-- On a proper linear 3-CNF, all off-diagonal pair tests permit both signs. -/
theorem no_distinct_tie (F : Formula n) (proper : ClauseLinearProbe.Proper F) (linear : ClauseLinearProbe.Linear F)
    (i j : Fin n) (distinct : i≠j) : (i,j)∉ties F := by
  rw [mem_ties,ClauseLinearTwoProbe.impossible_false F proper linear i false j true distinct]
  simp

end PhysicalPnp.ClauseQuotientCoverSearch
