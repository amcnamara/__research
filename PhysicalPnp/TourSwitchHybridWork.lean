import PhysicalPnp.TourSwitchHybrid

/-! Indexed work for every file and checked hint. Only the selected
algorithm contributes its exponential parameter. The final fixed polynomial
is evaluated at 2 raised to the smaller of the two measured exponents. -/
namespace PhysicalPnp.TourSwitchHybrid
open TourSwitchParse (Board schedule)
open TourSwitchFrontier (groups width orderFor dimension boardBudget hintLength verifyCost)
open TourSwitchRawBranch (lookupAllowance searchBound sideAllowance)
open TourSwitchWord (side)

def branchBudget (v d : ℕ) := 20*d*(v+1)^2+64*(v+1)^2+3*v+4

theorem branch_work (B : Board v) :
    (branchReport (schedule B)).work≤branchBudget v (2^B.large.length) := by
  have run:=TourSwitchBranch.work_bound B.base B.large B.small
  have total : (TourSwitchBranch.report B.base B.large B.small).work+lookupAllowance v B.large.length ≤
      searchBound v B.large.length B.small.length := by
    unfold searchBound
    exact Nat.add_le_add_right run _
  have small:=total.trans (TourSwitchRawBranch.shape_budget _ _ _ (TourSwitchParse.width_bound B))
  exact Nat.add_le_add_right (Nat.add_le_add_right small (3*v)) 4

def choiceBound (v d : ℕ) := boardBudget v d+branchBudget v d

theorem dispatch_work (hint : Option (List ℕ)) (B : Board (n+1)) :
    (dispatch (plan hint (schedule B)).value).work≤
      choiceBound (n+1) (2^(plan hint (schedule B)).value.profile.exponent) := by
  let D:=B.directory
  let o:=orderFor D hint
  let w:=width (groups D o)
  change (if decide (w≤B.large.length) then TourSwitchFrontier.boardReport D o else branchReport (schedule B)).work≤
    choiceBound (n+1) (2^min B.large.length w)
  by_cases h : w≤B.large.length
  · simp only [h,decide_true,if_true,Nat.min_eq_right h,choiceBound]
    exact (TourSwitchFrontier.boardReport_work D o (TourSwitchFrontier.orderFor_perm _ _)).trans (Nat.le_add_right _ _)
  · have le:=Nat.le_of_lt (Nat.lt_of_not_ge h)
    simp only [h,decide_false,Bool.false_eq_true,if_false,Nat.min_eq_left le,choiceBound]
    exact (branch_work B).trans (Nat.le_add_left _ _)

def atBudget (len v h d : ℕ) := loadBound len v h+choiceBound v d+2

theorem candidate_work (hint : Option (List ℕ)) (v : ℕ) (w : Word) :
    (candidateAt hint v w).work≤atBudget w.length v (hintLength hint) (2^exponent (measureAt hint v w).value) := by
  cases v with
  | zero=>change 1≤_; unfold atBudget; omega
  | succ n=>
    have prep:=load_work hint n w
    cases hit:TourSwitchParse.parse (n+1) w with
    | none=>
      have no : (load hint n w).value=none := by rw [load_value,hit]; rfl
      simp only [candidateAt,measureAt,no,Option.map_none]
      unfold atBudget; omega
    | some B=>
      have got : (load hint n w).value=some (plan hint (schedule B)).value := by rw [load_value,hit]; rfl
      simp only [candidateAt,measureAt,got,Option.map_some,exponent,Option.getD_some,atBudget]
      exact Nat.add_le_add_right (Nat.add_le_add prep (dispatch_work hint B)) _

def rawBound (len d hint : ℕ) := sideAllowance len+atBudget len len hint d+verifyCost len len+3

private theorem atBudget_mono_vertex {v t : ℕ} (le : v≤t) (len h d : ℕ) : atBudget len v h d≤atBudget len t h d := by
  unfold atBudget choiceBound branchBudget boardBudget TourSwitchFrontier.assemblyBound
    TourSwitchFrontier.widthBudget TourSwitchFrontier.stageBudget TourSwitchFrontier.layoutBudget
    TourSwitchFrontier.tableBudget TourSwitchFrontier.groupCost TourSwitchFrontier.regionAllowance
  gcongr
  exact loadBound_mono le len h

theorem reportWith_work (hint : Option (List ℕ)) (w : Word) : (reportWith hint w).work ≤
    rawBound w.length (2^exponent (measureWith hint w).value) (hintLength hint) := by
  let v:=side w.length
  have le : v≤w.length:=TourSwitchWord.side_le _
  have body:=(candidate_work hint v w).trans (atBudget_mono_vertex le _ _ _)
  have guard : verifyCost w.length v≤verifyCost w.length w.length := by unfold verifyCost; gcongr
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left body _) guard) 3

theorem report_work (w : Word) : (report w).work≤rawBound w.length (2^exponent (measure w).value) 0 :=
  reportWith_work none w

theorem rawBound_mono_dimension (len h : ℕ) {d e : ℕ} (le : d≤e) : rawBound len d h≤rawBound len e h := by
  unfold rawBound atBudget choiceBound branchBudget boardBudget TourSwitchFrontier.assemblyBound
    TourSwitchFrontier.stageBudget TourSwitchFrontier.layoutBudget TourSwitchFrontier.tableBudget
  gcongr

theorem reportWith_logarithmic (hint : Option (List ℕ)) (w : Word) (c : ℕ)
    (narrow : exponent (measureWith hint w).value≤(w.length+1).log2*c) :
    (reportWith hint w).work≤rawBound w.length ((w.length+1)^c) (hintLength hint) := by
  have dim : 2^exponent (measureWith hint w).value≤(w.length+1)^c := calc
    _ ≤ 2^((w.length+1).log2*c) := Nat.pow_le_pow_right (by decide) narrow
    _ = (2^(w.length+1).log2)^c := pow_mul _ _ _
    _ ≤ (w.length+1)^c := Nat.pow_le_pow_left (Nat.log2_self_le (Nat.succ_ne_zero _)) c
  exact (reportWith_work hint w).trans (rawBound_mono_dimension _ _ dim)

end PhysicalPnp.TourSwitchHybrid
