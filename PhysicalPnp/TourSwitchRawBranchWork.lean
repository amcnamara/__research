import PhysicalPnp.TourSwitchRawBranch
import PhysicalPnp.TourSwitchParseWork

/-! End-to-end indexed ledger. It charges the initial length read and
square search, preparing the matching and factor directory, materializing
their lookups, searching, and writing the numeric successor list. -/
namespace PhysicalPnp.TourSwitchRawBranch
open TourSwitchParse TourSwitchWord
open TourSwitchBranch (leafBound nodeBound)

/-- Length traversal, building the list of candidate sides, and one
multiplication, comparison and branch for each candidate, including the
final unsuccessful comparison on a nonsquare word. -/
def sideAllowance (len : ℕ) := 8*(len+1)

/-- The parsed factor reads a cached representative, then, when active,
reads the opposite port and its matched predecessor. Sixty extra indexed
operations per factor or base lookup cover these bounded port accesses. -/
def lookupAllowance (n b : ℕ) := n*(b+1)*60

def report (bits : Word) : TourSwitchMerge.Meter (Option (List ℕ)) :=
  let len:=bits.length
  let n:=side len
  let parsed:=prepare n bits
  let front:=sideAllowance len+parsed.steps+2
  match parsed.value with
  | none=>⟨none,front⟩
  | some s=>
    let run:=TourSwitchBranch.report s.board.base s.large s.small
    ⟨run.value.map (fun w=>destinations w.next),front+run.work+lookupAllowance n s.large.length+3*n+4⟩

theorem report_value (bits : Word) : (report bits).value=solve bits := by
  unfold report solve typed atSize boardSearch
  dsimp only
  rw [prepare_value]
  cases h : parse (side bits.length) bits with
  | none=>rfl
  | some B=>
    change (TourSwitchBranch.solve B.base B.large B.small).map _=
      ((TourSwitchBranch.solve B.base B.large B.small).map _).map _
    cases TourSwitchBranch.solve B.base B.large B.small <;> rfl

def frontBound (len n : ℕ) := sideAllowance len+4*len+6+500*(n+1)^3+3*n+6

def searchBound (n b m : ℕ) :=
  2^b*(leafBound n m+nodeBound n)+(2*n+2)*(b+1)+3+lookupAllowance n b

theorem steps_parsed (bits : Word) (B : Board (side bits.length))
    (parsed : parse (side bits.length) bits=some B) :
    (report bits).work≤frontBound bits.length (side bits.length)+
      searchBound (side bits.length) B.large.length B.small.length := by
  have first:=prepare_steps (side bits.length) bits
  have chosen : (prepare (side bits.length) bits).value=some (schedule B) := by rw [prepare_value,parsed]; rfl
  have branch_:=TourSwitchBranch.work_bound B.base B.large B.small
  unfold report
  dsimp only
  rw [chosen]
  change sideAllowance bits.length+(prepare _ bits).steps+2+
    (TourSwitchBranch.report B.base B.large B.small).work+
    lookupAllowance _ B.large.length+3*(side bits.length)+4≤_
  unfold frontBound searchBound
  omega

theorem steps_invalid (bits : Word) (bad : parse (side bits.length) bits=none) :
    (report bits).work≤frontBound bits.length (side bits.length) := by
  have first:=prepare_steps (side bits.length) bits
  have no : (prepare (side bits.length) bits).value=none := by rw [prepare_value,bad]; rfl
  unfold report
  dsimp only
  rw [no]
  change sideAllowance bits.length+(prepare _ bits).steps+2≤_
  unfold frontBound
  omega

theorem shape_budget (n b m : ℕ) (wide : 3*b+2*m≤n) :
    searchBound n b m≤20*2^b*(n+1)^2+64*(n+1)^2 := by
  have hm : m≤n := by omega
  have hb : b+1≤n+1 := by omega
  have leaf_ : leafBound n m+nodeBound n≤20*(n+1)^2 := by
    unfold leafBound nodeBound
    nlinarith [Nat.mul_le_mul_left (6*n+6) hm]
  have setup : (2*n+2)*(b+1)+3+lookupAllowance n b≤64*(n+1)^2 := by
    unfold lookupAllowance
    nlinarith [Nat.mul_le_mul_left (2*n+2) hb,Nat.mul_le_mul_left n hb]
  unfold searchBound
  nlinarith [Nat.mul_le_mul_left (2^b) leaf_]

theorem steps_parameter (bits : Word) (B : Board (side bits.length))
    (parsed : parse (side bits.length) bits=some B) :
    (report bits).work≤frontBound bits.length (side bits.length)+
      20*2^B.large.length*(side bits.length+1)^2+64*(side bits.length+1)^2 := by
  have first:=steps_parsed bits B parsed
  have price:=shape_budget _ _ _ (width_bound B)
  omega

theorem logarithmic (bits : Word) (B : Board (side bits.length))
    (parsed : parse (side bits.length) bits=some B) (k : ℕ)
    (few : B.large.length≤(bits.length+1).log2*k) :
    (report bits).work≤frontBound bits.length (side bits.length)+
      20*(bits.length+1)^k*(side bits.length+1)^2+64*(side bits.length+1)^2 := by
  have exp : 2^B.large.length≤(bits.length+1)^k := calc
    _ ≤ 2^((bits.length+1).log2*k) := Nat.pow_le_pow_right (by decide) few
    _ = (2^(bits.length+1).log2)^k := pow_mul _ _ _
    _ ≤ _ := Nat.pow_le_pow_left (Nat.log2_self_le (Nat.succ_ne_zero _)) _
  refine (steps_parameter bits B parsed).trans ?_
  gcongr

/-- The worst-case exponent uses at least three distinct sites per long
switch. steps_parsed keeps the smaller exponent for the actual word. -/
theorem steps (bits : Word) :
    (report bits).work≤frontBound bits.length (side bits.length)+
      20*2^(side bits.length/3)*(side bits.length+1)^2+64*(side bits.length+1)^2 := by
  let n:=side bits.length
  cases parsed : parse n bits with
  | none=>
    have h:=steps_invalid bits parsed
    omega
  | some B=>
    have h:=steps_parsed bits B parsed
    have width_:=width_bound B
    have price:=shape_budget n _ _ width_
    have exp : B.large.length≤n/3 := by omega
    have scaled : 20*2^B.large.length*(n+1)^2≤20*2^(n/3)*(n+1)^2 := by
      gcongr
      decide
    change (report bits).work≤frontBound bits.length n+20*2^(n/3)*(n+1)^2+64*(n+1)^2
    change (report bits).work≤frontBound bits.length n+searchBound n B.large.length B.small.length at h
    omega

end PhysicalPnp.TourSwitchRawBranch
