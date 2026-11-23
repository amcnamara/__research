import PhysicalPnp.ClauseWalshStarParameters

/-! A matched finite SAT/UNSAT pair on the same connected star, with two
additional boundary literals on existing sites. The same public proposal
achieves the exact minimum in both cases. -/

namespace PhysicalPnp.ClauseWalshStar

open LocalReferenceSpin (Formula)
open Std.Sat

def firstLeaf (b : ℕ) : Fin (b+2) := (0 : Fin (b+1)).succ

def matched (b : ℕ) (flag : Bool) : Formula (b+2) :=
  formula (b+1)++[[(hub (b+1),false)],[(firstLeaf b,flag)]]

theorem matched_shape (b : ℕ) :
    ((matched b true).map (List.map Prod.fst))=((matched b false).map (List.map Prod.fst)) := by
  simp [matched]

theorem matched_counts (b : ℕ) (flag : Bool) :
    (matched b flag).length=b+3 ∧ ((matched b flag).map List.length).sum=2*b+4 := by
  constructor
  · simp [matched,clause_count]
  · have per (k : ℕ) : ((formula k).map List.length).sum=2*k := by
      rw [formula,List.map_ofFn,List.sum_ofFn]
      simp [Function.comp_def,arm,Nat.mul_comm]
    simp [matched,per,Nat.mul_add]

private theorem boundary (b : ℕ) (flag : Bool) (x : Fin (b+2)→Bool) :
    (matched b flag).eval x=true ↔
      (formula (b+1)).eval x=true ∧ x (hub (b+1))=false ∧ x (firstLeaf b)=flag := by
  simp [matched,CNF.Clause.eval]

theorem matched_model (b : ℕ) (flag : Bool) (x : Fin (b+2)→Bool) :
    (matched b flag).eval x=true ↔ flag=true ∧ x=shortcut (b+1) := by
  rw [boundary,sat_iff]
  constructor
  · rintro ⟨hubCase,flat,endBit⟩
    obtain leavesTrue := hubCase.resolve_left (by simp [flat])
    have flagTrue := (leavesTrue (0:Fin (b+1))).symm.trans endBit
    refine ⟨flagTrue.symm,?_⟩
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simpa [shortcut,hub] using flat
    · simpa [shortcut,hub,Fin.succ_ne_zero] using leavesTrue j
  · rintro ⟨rfl,rfl⟩
    exact ⟨Or.inr (fun i=>by simp [shortcut,hub,Fin.succ_ne_zero]),by simp [shortcut],by simp [shortcut,firstLeaf,hub]⟩

/-- Given the raw CNF, evaluating the fixed hub-low, leaves-high row decides
both signs of the public selector on this family. -/
theorem proposal_decides (b : ℕ) (flag : Bool) :
    (matched b flag).eval (shortcut (b+1))=flag := by
  apply Bool.eq_iff_iff.mpr
  simp [matched_model]

theorem proposal_energy (b : ℕ) (flag : Bool) :
    EqualityChainCut.violations (matched b flag) (shortcut (b+1))=if flag then 0 else 1 := by
  have zero := (EqualityChainCut.zero_violations ..).mpr (shortcut_model (b+1))
  have append (F G : Formula (b+2)) (x : Fin (b+2)→Bool) : EqualityChainCut.violations (F++G) x=
      EqualityChainCut.violations F x+EqualityChainCut.violations G x := by simp [EqualityChainCut.violations]
  rw [matched,append,zero,zero_add]
  cases flag <;> simp [EqualityChainCut.violations,CNF.Clause.eval,shortcut,hub,firstLeaf]

theorem matched_minimum (b : ℕ) (flag : Bool) (x : Fin (b+2)→Bool) :
    (if flag then 0 else 1)≤EqualityChainCut.violations (matched b flag) x := by
  cases flag
  · change 1≤_
    apply Nat.succ_le_of_lt
    apply Nat.pos_of_ne_zero
    intro z
    have h := (matched_model b false x).mp ((EqualityChainCut.zero_violations ..).mp z)
    exact Bool.noConfusion h.1
  · exact Nat.zero_le _

theorem physical_cut (b : ℕ) :
    IsingImprovement.weight (matched b true)
      (EqualityChainCut.candidate (matched b true) (shortcut (b+1)))= -2 ∧
      ∀ mask,0≤IsingImprovement.weight (matched b false) mask := by
  constructor
  · rw [EqualityChainCut.candidate_weight,proposal_energy]
    decide
  · intro mask
    by_contra! neg
    obtain ⟨x⟩ := (IsingImprovement.cuts_iff _).mp ⟨mask,neg⟩
    exact Bool.noConfusion ((matched_model b false x.val).mp x.property).1

end PhysicalPnp.ClauseWalshStar
