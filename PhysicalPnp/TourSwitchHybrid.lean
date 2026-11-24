import PhysicalPnp.TourSwitchHybridMeasure

/-! One matching parse feeds a measured choice between two constructive
tour readers. The test on the two integer exponents executes before either
search. Returned destinations are checked again against the original file. -/
namespace PhysicalPnp.TourSwitchHybrid
open TourSwitchBasis (Meter)
open TourSwitchParse (Board Represents Regular Cover Schedule schedule parse matrix)
open TourSwitchRawBranch (Hamiltonian destinations verify)
open TourSwitchWord (side)
open TourSwitchFrontier (groups width orderFor orderFor_perm)
open TourSwitchMerge (Table Stores)

def branchReport (s : Schedule v) : Meter (Option (List ℕ)) :=
  let ans:=TourSwitchBranch.report s.board.base s.large s.small
  ⟨ans.value.map (fun w=>destinations w.next),ans.work+
    TourSwitchRawBranch.lookupAllowance v s.large.length+3*v+4⟩

theorem branch_value (B : Board v) :
    (branchReport (schedule B)).value=(TourSwitchRawBranch.boardSearch B).map destinations := by
  unfold branchReport TourSwitchRawBranch.boardSearch TourSwitchBranch.solve
  simp only [Option.map_map]
  rfl

def dispatch (p : Plan n) : Meter (Option (List ℕ)) :=
  if p.profile.useFrontier then TourSwitchFrontier.boardReport p.directory p.order else branchReport p.data

/-- Used only in the proofs to identify the selected constructive table. -/
def view (hint : Option (List ℕ)) (B : Board (n+1)) : Option (Table (n+1)) :=
  let D:=B.directory
  let o:=orderFor D hint
  if width (groups D o)≤B.large.length then TourSwitchFrontier.boardSolve D o
  else TourSwitchRawBranch.boardSearch B

theorem dispatch_value (hint : Option (List ℕ)) (B : Board (n+1)) :
    (dispatch (plan hint (schedule B)).value).value=(view hint B).map destinations := by
  let D:=B.directory
  let o:=orderFor D hint
  change (if decide (width (groups D o)≤B.large.length) then TourSwitchFrontier.boardReport D o
    else branchReport (schedule B)).value=(if width (groups D o)≤B.large.length then
    TourSwitchFrontier.boardSolve D o else TourSwitchRawBranch.boardSearch B).map destinations
  by_cases h : width (groups D o)≤B.large.length
  · simpa only [h,decide_true,if_true] using TourSwitchFrontier.boardReport_value D o
  · simpa only [h,decide_false,Bool.false_eq_true,if_false] using branch_value B

theorem view_complete (hint : Option (List ℕ)) (B : Board (n+1))
    {A : TourSwitchParse.Matrix (n+1)} (spec : Represents B A) : (view hint B).isSome=true ↔ Hamiltonian A := by
  unfold view
  dsimp only
  split
  · exact TourSwitchFrontier.board_complete _ _ (orderFor_perm _ _) spec
  · exact TourSwitchRawBranch.board_complete B _ spec

theorem view_sound (hint : Option (List ℕ)) (B : Board (n+1))
    {A : TourSwitchParse.Matrix (n+1)} (spec : Represents B A) (v : Table (n+1))
    (found : view hint B=some v) :
    ∃p : TourSwitchParse.Perm (n+1),Stores v p ∧ Cover A p ∧ p.IsCycleOn Set.univ := by
  unfold view at found
  dsimp only at found
  split at found
  · exact TourSwitchFrontier.board_sound _ _ (orderFor_perm _ _) spec v found
  · exact TourSwitchRawBranch.board_sound B _ spec v found

def candidateAt (hint : Option (List ℕ)) : ℕ→Word→Meter (Option (List ℕ))
  | 0,_=>⟨none,1⟩
  | n+1,w=>
    let observed:=load hint n w
    match observed.value with
    | none=>⟨none,observed.work+1⟩
    | some p=>
      let result:=dispatch p
      ⟨result.value,observed.work+result.work+2⟩

theorem candidate_succ (hint : Option (List ℕ)) (n : ℕ) (w : Word) :
    (candidateAt hint (n+1) w).value=(parse (n+1) w).bind (fun B=>(view hint B).map destinations) := by
  unfold candidateAt
  dsimp only
  rw [load_value]
  cases parse (n+1) w with
  | none=>rfl
  | some B=>exact dispatch_value _ _

theorem candidate_complete (hint : Option (List ℕ)) (v : ℕ) (w : Word) :
    (candidateAt hint v w).value.isSome=true ↔ w.length=v*v ∧ Regular (matrix v w) ∧ Hamiltonian (matrix v w) := by
  cases v with
  | zero=>exact ⟨fun h=>by contradiction,fun h=>False.elim (Nat.not_lt_zero _ h.2.1.positive)⟩
  | succ n=>
    rw [candidate_succ]
    cases result : parse (n+1) w with
    | none=>
      have no : ¬(w.length=(n+1)*(n+1) ∧ Regular (matrix (n+1) w)) := by
        intro yes
        have h:=(TourSwitchParse.parse_isSome _ w).mpr yes
        simp [result] at h
      simp; tauto
    | some B=>
      have shape:=(TourSwitchParse.parse_isSome _ w).mp (Option.isSome_iff_exists.mpr ⟨B,result⟩)
      have ok:=view_complete hint B (TourSwitchParse.parse_spec _ w B result)
      cases h:view hint B <;> simpa [h,shape.1,shape.2] using ok

theorem candidate_sound (hint : Option (List ℕ)) (v : ℕ) (w : Word) (out : List ℕ)
    (hit : (candidateAt hint v w).value=some out) :
    ∃p : TourSwitchParse.Perm v,out=List.ofFn (fun i=>(p i).val) ∧ Cover (matrix v w) p ∧ p.IsCycleOn Set.univ := by
  cases v with
  | zero=>contradiction
  | succ n=>
    rw [candidate_succ] at hit
    obtain ⟨B,parsed,found⟩:=Option.bind_eq_some.mp hit
    obtain ⟨table,ok,rfl⟩:=Option.map_eq_some_iff.mp found
    obtain ⟨p,stored,legal,full⟩:=view_sound hint B (TourSwitchParse.parse_spec _ w B parsed) table ok
    exact ⟨p,congrArg List.ofFn (funext fun i=>congrArg Fin.val (stored i)),legal,full⟩

def reportWith (hint : Option (List ℕ)) (w : Word) : Meter (Option (List ℕ)) :=
  let len:=w.length
  let v:=side len
  let got:=candidateAt hint v w
  ⟨got.value.filter (verify w),TourSwitchRawBranch.sideAllowance len+got.work+TourSwitchFrontier.verifyCost len v+3⟩

def report (w : Word) := reportWith none w
def solveWith (hint : Option (List ℕ)) (w : Word) := (reportWith hint w).value
def solve (w : Word) := solveWith none w

theorem candidate_verified (hint : Option (List ℕ)) (w : Word) (out : List ℕ)
    (hit : (candidateAt hint (side w.length) w).value=some out) : verify w out=true := by
  have yes:=(candidate_complete hint _ w).mp (Option.isSome_iff_exists.mpr ⟨out,hit⟩)
  exact (TourSwitchRawBranch.verify_iff w out).mpr ⟨yes.1,yes.2.1,candidate_sound hint _ w out hit⟩

theorem solveWith_eq (hint : Option (List ℕ)) (w : Word) :
    solveWith hint w=(candidateAt hint (side w.length) w).value := by
  unfold solveWith reportWith
  dsimp only
  cases hit:(candidateAt hint (side w.length) w).value with
  | none=>rfl
  | some out=>simp [candidate_verified hint w out hit]

theorem solveWith_complete (hint : Option (List ℕ)) (w : Word) :
    (solveWith hint w).isSome=true ↔ ∃v,w.length=v*v ∧ Regular (matrix v w) ∧ Hamiltonian (matrix v w) := by
  rw [solveWith_eq,candidate_complete]
  constructor
  · exact fun h=>⟨_,h⟩
  · rintro ⟨v,len,reg,h⟩
    have size : side w.length=v := len ▸ TourSwitchWord.side_square v
    rw [size]
    exact ⟨len,reg,h⟩

theorem solve_complete (w : Word) : (solve w).isSome=true ↔
    ∃v,w.length=v*v ∧ Regular (matrix v w) ∧ Hamiltonian (matrix v w) := solveWith_complete none w

theorem verified (w : Word) (out : List ℕ) (hit : solve w=some out) : verify w out=true := by
  rw [solve,solveWith_eq] at hit
  exact candidate_verified none w out hit

theorem output_spec (w : Word) (out : List ℕ) (hit : solve w=some out) :
    ∃p : TourSwitchParse.Perm (side w.length),out=List.ofFn (fun i=>(p i).val) ∧
      Cover (matrix (side w.length) w) p ∧ p.IsCycleOn Set.univ := by
  rw [solve,solveWith_eq] at hit
  exact candidate_sound none _ w out hit

end PhysicalPnp.TourSwitchHybrid
