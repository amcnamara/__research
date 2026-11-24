import PhysicalPnp.TourSwitchHybrid

/-! A failed large-switch search evaluates both children of every visited
internal node. The lower charge comes from the same short-circuiting meter
that the raw hybrid reader executes. -/
namespace PhysicalPnp.TourSwitchBranch
open TourSwitchMerge (Table Pair Permutation)

theorem failed_split (v q : Table n) (small : List (Pair n)) (qs : List (Table n))
    (miss : (search v small (q::qs)).value = none) :
    (search v small qs).value = none ∧ (search (compose v q) small qs).value = none ∧
    (search v small (q::qs)).work =
      (search v small qs).work + (search (compose v q) small qs).work + 3*n+7 := by
  cases off : (search v small qs).value with
  | some w => simp [search, off] at miss
  | none =>
    cases on_ : (search (compose v q) small qs).value with
    | some w => simp [search, off, on_] at miss
    | none => simp [search, off]

/-- The leaf wrapper charges at least three units. A failed internal node
charges both subcalls and another three units per table cell plus seven. -/
def failureFloor (n b : ℕ) := 3*2^b + (3*n+7)*(2^b-1)

private theorem floor_succ (n b : ℕ) :
    failureFloor n (b+1) = failureFloor n b + failureFloor n b + 3*n+7 := by
  have pos : 0 < 2^b := by positivity
  have branches : 2^b*2-1=(2^b-1)+(2^b-1)+1 := by omega
  unfold failureFloor
  rw [pow_succ, branches]
  ring

theorem search_failed_work (v : Table n) (small : List (Pair n)) (tabs : List (Table n))
    (miss : (search v small tabs).value=none) : failureFloor n tabs.length ≤ (search v small tabs).work := by
  induction tabs generalizing v with
  | nil =>
    change failureFloor n 0 ≤ _ + _ + 3
    simp [failureFloor]
  | cons q qs ih =>
    obtain ⟨off,on_,work⟩ := failed_split v q small qs miss
    rw [List.length_cons, floor_succ, work]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (ih v off) (ih _ on_)) _) _

theorem report_failed_work (p : Permutation n) (large : List (Permutation n)) (small : List (Pair n))
    (miss : (report p large small).value=none) : failureFloor n large.length ≤ (report p large small).work := by
  have h := search_failed_work _ _ _ miss
  rw [List.length_map] at h
  change _ ≤ (search _ _ _).work + _ + 3
  omega

end PhysicalPnp.TourSwitchBranch

namespace PhysicalPnp.TourSwitchHybrid
open TourSwitchBranch (failureFloor)

private theorem branch_failed (s : TourSwitchParse.Schedule v) (miss : (branchReport s).value=none) :
    failureFloor v s.large.length ≤ (branchReport s).work := by
  have failed : (TourSwitchBranch.report s.board.base s.large s.small).value=none := by
    simpa only [branchReport, Option.map_eq_none_iff] using miss
  have h := TourSwitchBranch.report_failed_work _ _ _ failed
  change _ ≤ (TourSwitchBranch.report _ _ _).work + _ + _ + 4
  omega

private theorem candidate_failed (hint : Option (List ℕ)) (n : ℕ) (w : Word) (p : Profile)
    (measured : (measureAt hint (n+1) w).value=some p) (choice : p.long < p.frontier)
    (miss : (candidateAt hint (n+1) w).value=none) :
    failureFloor (n+1) p.long ≤ (candidateAt hint (n+1) w).work := by
  obtain ⟨P, loaded, rfl⟩ := Option.map_eq_some_iff.mp measured
  have use : P.profile.useFrontier=false := by simp [Profile.useFrontier, Nat.not_le.mpr choice]
  have rejected : (branchReport P.data).value=none := by
    simpa only [candidateAt, loaded, dispatch, use, Bool.false_eq_true, if_false] using miss
  have h := branch_failed _ rejected
  rw [P.long_eq]
  simp only [candidateAt, loaded, dispatch, use, Bool.false_eq_true, if_false]
  omega

/-- The whole raw file, optional order hint and actual failed verdict suffice.
The strict comparison is the reader's dispatch rule, which selects the
frontier program on ties. -/
theorem failed_enumeration_floor (hint : Option (List ℕ)) (w : Word) (p : Profile)
    (measured : (measureWith hint w).value=some p) (choice : p.long<p.frontier)
    (reject : (solveWith hint w).isSome=false) :
    failureFloor (TourSwitchWord.side w.length) p.long ≤ (reportWith hint w).work := by
  rw [solveWith_eq] at reject
  have miss : (candidateAt hint (TourSwitchWord.side w.length) w).value=none := by
    cases h : (candidateAt hint (TourSwitchWord.side w.length) w).value <;> simp_all
  cases dim : TourSwitchWord.side w.length with
  | zero => simp [measureWith, dim, measureAt] at measured
  | succ n =>
    have obs : (measureAt hint (n+1) w).value=some p := by simpa only [measureWith, dim] using measured
    rw [dim] at miss
    have bound := candidate_failed hint n w p obs choice miss
    simp only [reportWith, dim]
    omega

theorem failed_enumeration (hint : Option (List ℕ)) (w : Word) (p : Profile)
    (measured : (measureWith hint w).value=some p) (choice : p.long<p.frontier)
    (reject : (solveWith hint w).isSome=false) : 2^p.long ≤ (reportWith hint w).work := by
  apply le_trans _ (failed_enumeration_floor hint w p measured choice reject)
  unfold failureFloor
  omega

end PhysicalPnp.TourSwitchHybrid
