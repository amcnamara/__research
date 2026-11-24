import PhysicalPnp.TourSwitchRegularizationPorts
import PhysicalPnp.ClauseEnergyPolynomialCost

/-! Construct the two adjacency directories once. Checking a row or column
against a singleton or a two-element list inspects at most three list
constructors. Subsequent scans reuse these actual lists by indexed access. -/
namespace PhysicalPnp.TourSwitchRegularization

open TourSwitchParse (Census census validate neighbors)
open ClauseEnergyPolynomial (Meter)

def collect (f : Fin n → Bool) : List (Fin n) → Meter (List (Fin n))
  | [] => ⟨[],1⟩
  | i::is => let t := collect f is
             ⟨if f i then i::t.value else t.value,4+t.work⟩

theorem collect_spec (f : Fin n → Bool) (xs : List (Fin n)) :
    (collect f xs).value=xs.filter f ∧ (collect f xs).work=4*xs.length+1 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons i is ih => cases h : f i <;> simp [collect,h,ih.1,ih.2]; all_goals omega

def catalog (A : Board n) : Meter (Census n) :=
  let is := List.finRange n
  let rows := Vector.ofFn (fun i => (collect (A i) is).value)
  let cols := Vector.ofFn (fun j => (collect (fun i => A i j) is).value)
  ⟨⟨rows,cols⟩,2*n*(4*is.length+3)+2*n+4⟩

theorem catalog_spec (A : Board n) : (catalog A).value=census A ∧ (catalog A).work=8*n^2+8*n+4 := by
  constructor
  · simp [catalog,census,neighbors,collect_spec]
  · simp [catalog]; ring

def hasTwo : List α → Bool
  | [_,_] => true
  | _ => false

private theorem hasTwo_spec (xs : List α) : hasTwo xs=(xs.length==2) := by
  rcases xs with _|⟨a,l⟩; · rfl
  rcases l with _|⟨b,l⟩; · rfl
  cases l <;> rfl

def only [DecidableEq α] (i : α) : List α → Bool
  | [a] => decide (a=i)
  | _ => false

private theorem only_iff [DecidableEq α] (i : α) (xs : List α) : only i xs=true ↔ xs=[i] := by
  rcases xs with _|⟨a,l⟩; · simp [only]
  cases l <;> simp [only]

def testRows (A : Board n) (C : Census n) : List (Fin n) → Meter Bool
  | [] => ⟨true,1⟩
  | i::is =>
    if !A i i && hasTwo C.row[i.val] && hasTwo C.col[i.val] then
      let tail := testRows A C is
      ⟨tail.value,12+tail.work⟩
    else ⟨false,12⟩

theorem testRows_spec (A : Board n) (C : Census n) (is : List (Fin n)) :
    (testRows A C is).value=is.all (fun i => !A i i && (C.row[i.val].length==2) && (C.col[i.val].length==2)) ∧
    (testRows A C is).work≤12*is.length+1 := by
  induction is with
  | nil => exact ⟨rfl,by rfl⟩
  | cons i is ih =>
    cases b : (!A i i && hasTwo C.row[i.val] && hasTwo C.col[i.val]) <;>
      simp only [testRows,b,Bool.false_eq_true,if_false,if_true,List.all_cons,←hasTwo_spec,
        List.length_cons,Bool.false_and,Bool.true_and,true_and,ih.1] <;> omega

def findPair (C : Census n) : List (Fin n × Fin n) → Meter (Option (Fin n × Fin n))
  | [] => ⟨none,1⟩
  | (i,j)::rest =>
    if only j C.row[i.val] || only i C.col[j.val] then ⟨some (i,j),12⟩ else
      let tail := findPair C rest
      ⟨tail.value,12+tail.work⟩

theorem findPair_spec (A : Board n) (ps : List (Fin n × Fin n)) :
    (findPair (census A) ps).value=ps.find? (fun e => decide (Critical A e.1 e.2)) ∧
    (findPair (census A) ps).work≤12*ps.length+1 := by
  induction ps with
  | nil => exact ⟨rfl,by rfl⟩
  | cons e ps ih =>
    obtain ⟨i,j⟩ := e
    have eq : (only j (census A).row[i.val] || only i (census A).col[j.val])=decide (Critical A i j) := by
      apply Bool.eq_iff_iff.mpr; simp [only_iff,census,Critical]
    cases b : decide (Critical A i j) <;>
      simp only [findPair,eq,b,List.find?_cons,Bool.false_eq_true,if_false,if_true,
        List.length_cons,ih.1,true_and] <;> omega

inductive Action (n : ℕ)
  | ready | stop | force (i j : Fin n)
  deriving DecidableEq

def action (A : Board n) : Action n :=
  if validate A (census A) then .ready else
    match chooseEdge A with | none => .stop | some (i,j) => .force i j

def inspect (A : Board n) : Meter (Action n) :=
  let cs := catalog A
  let is := List.finRange n
  let test := testRows A cs.value is
  if decide (0<n) && test.value then ⟨.ready,cs.work+test.work+2*n+4⟩ else
    let choice := findPair cs.value (is.product is)
    let a := match choice.value with | none => .stop | some (i,j) => .force i j
    ⟨a,cs.work+test.work+choice.work+4*n^2+4*n+8⟩

theorem inspect_value (A : Board n) : (inspect A).value=action A := by
  simp only [inspect,action,validate,(catalog_spec A).1,(testRows_spec ..).1,(findPair_spec ..).1,chooseEdge]
  split <;> rfl

theorem inspect_work (A : Board n) : (inspect A).work≤24*n^2+24*n+14 := by
  have grow := (catalog_spec A).2
  have valid := (testRows_spec A (catalog A).value (List.finRange n)).2
  have scan := (findPair_spec A ((List.finRange n).product (List.finRange n))).2
  rw [←(catalog_spec A).1] at scan
  have plen : ((List.finRange n).product (List.finRange n)).length=n*n :=
    (List.length_product ..).trans (by simp)
  simp only [plen,List.length_finRange] at valid scan
  simp only [inspect]
  split <;> nlinarith

end PhysicalPnp.TourSwitchRegularization
