import PhysicalPnp.ClauseLocalAffineValidation
import PhysicalPnp.ParityBasisColumnCost

/-! Indexed finite-record work for the executable solver. Dense matrix input
charges support scans, row construction and list traversal. The pivot ledger
includes source reads, XORs, candidate pivot entries, row pointers and tail
index traversal. The remaining charges cover eager syndrome bits, comparison,
back substitution, copying an updated data vector, local extraction and the
final shared-address check. Natural indices and array accesses use unit cost. -/
namespace PhysicalPnp.ClauseLocalAffineWork

open PhysicalPnp.ClauseLocalAffine

structure Meter (A : Type*) where
  value : A
  work : ℕ

/-- Each of n dense input bits may scan the entire indexed support. -/
def prepare (n : ℕ) : List (Equation n)→ℕ
  | [] => 0
  | e::es => n*(e.1.card+2)+6+prepare n es

private theorem prepare_bound (es : List (Equation n)) : prepare n es≤(n*(n+2)+6)*es.length := by
  induction es with
  | nil => simp [prepare]
  | cons e es ih =>
    have h : e.1.card≤n := by simpa using e.1.card_le_univ
    have q := Nat.mul_le_mul_left n (Nat.add_le_add_right h 2)
    change n*(e.1.card+2)+6+prepare n es≤(n*(n+2)+6)*(es.length+1)
    rw [Nat.mul_succ]
    exact (Nat.add_le_add (Nat.add_le_add_right q 6) ih).trans_eq (Nat.add_comm ..)

/-- An indexed read may pass through up to t restricted tails after check
rows. Charge this on every pivot event, plus row/vector bookkeeping. -/
def pivotUnits (d : ParityBasis.Dense.Report n t) :=
  (t+1)*(3*d.siteReads+2*d.xors+4*d.pivotEntries+8*(t+1)^2)

def pivotBound (n t : ℕ) := (t+1)*(3*((2*n+1)*t^2)+2*(n*t^2)+4*(n*t)+8*(t+1)^2)

def gaussianBound (n t : ℕ) :=
  (n*(n+2)+6)*t+pivotBound n t+5*t^2+(3*t+3)+(n+5*t^2+(2*n+4)*t)+n*t

def candidateReport (es : List (Equation n)) : Meter (Option (Vector Bool n)) :=
  let d := ParityBasis.Dense.report (lhs es)
  let y := rhs es
  let check := ParityBasis.Dense.run d.plan y
  let common := prepare n es+pivotUnits d+check.work+(3*es.length+3)
  if check.value=Vector.replicate d.plan.checks false then
    let back := ParityBasis.Dense.back d.plan y
    ⟨some back.value,common+back.work+n*es.length⟩
  else ⟨none,common⟩

private theorem syndrome_buffer (P : ParityBasis.Plan n t) (y : Vector Bool t) :
    (ParityBasis.Dense.run P y).value=P.syndromeVector y.get := by
  apply Vector.ext
  intro i hi
  exact congrFun ((ParityBasis.Dense.run_eq P y).trans (P.read_syndromeVector y.get).symm) ⟨i,hi⟩

theorem candidate_value (es : List (Equation n)) :
    (candidateReport es).value.map Vector.get=candidate es := by
  unfold candidateReport candidate findPlan
  simp only [syndrome_buffer]
  split
  · simp only [Option.map_some,ParityBasis.Dense.back_eq]; rfl
  · rfl

theorem gaussian_work (es : List (Equation n)) : (candidateReport es).work≤gaussianBound n es.length := by
  let d := ParityBasis.Dense.report (lhs es)
  have len : (lhs es).length=es.length := List.length_map ..
  have units : pivotUnits d≤pivotBound n es.length := by
    apply LE.le.trans_eq _ (congrArg (pivotBound n) len)
    obtain ⟨reads,xors,pivots⟩ := ParityBasis.Dense.report_cost (lhs es)
    unfold pivotUnits pivotBound
    gcongr
  have check := (ParityBasis.Dense.run_work d.plan (rhs es)).trans_eq (congrArg (fun t=>5*t^2) len)
  have back := (ParityBasis.Dense.back_work d.plan (rhs es)).trans_eq (congrArg (fun t=>n+5*t^2+(2*n+4)*t) len)
  dsimp only [d] at units check back
  have prep := prepare_bound es
  unfold candidateReport gaussianBound
  dsimp only
  split
  · change prepare n es+pivotUnits d+_+(3*es.length+3)+_+n*es.length≤_
    dsimp only [d]
    omega
  · change prepare n es+pivotUnits d+_+(3*es.length+3)≤_
    dsimp only [d]
    omega

theorem gaussian_mono (n : ℕ) {a b : ℕ} (h : a≤b) : gaussianBound n a≤gaussianBound n b := by
  unfold gaussianBound pivotBound
  gcongr

/-- The first term bills the enumeration, table lookup and mask construction
for each bounded local word. The second bills parity and comparison per
mask/accepted row. The last terms cover support lifting and row traversal. -/
def localUnits (r words masks checks emitted : ℕ) :=
  (3*(r+1)^2+8)*words+(4*(r+1)+6)*checks+(2*(r+1)^2+7)*emitted+(2*(r+1)+5)*masks+1

private theorem local_mono {r w m c e R W M C E : ℕ} (hr : r≤R) (hw : w≤W) (hm : m≤M) (hc : c≤C) (he : e≤E) :
    localUnits r w m c e≤localUnits R W M C E := by unfold localUnits; gcongr

def prepareBlock (B : Block n) : Meter (List (Equation n)) :=
  let r := B.address.length
  let words := Transmission.assignments r
  let rows := words.filter B.table.get
  let ms := words.map (fun x=>Finset.univ.filter (fun i=>x i))
  let es := match rows with
    | [] => [(∅,true)]
    | anchor::tail =>
      let pairs := ms.map (fun s=>(s,ClauseWalsh.parity s anchor))
      pairs.filter (fun e=>tail.all (fun x=>ClauseWalsh.parity e.1 x==e.2))
  let output := es.map B.lift
  ⟨output,localUnits r words.length ms.length (ms.length*rows.length) output.length⟩

theorem prepareBlock_value (B : Block n) : (prepareBlock B).value=blockEquations B := by
  cases h : accepted B.table with
  | nil =>
    have eq : (Transmission.assignments B.address.length).filter B.table.get=[] := h
    simp [prepareBlock,blockEquations,localEquations,h,eq]
  | cons a rest =>
    have eq : (Transmission.assignments B.address.length).filter B.table.get=a::rest := h
    simp [prepareBlock,blockEquations,localEquations,h,eq,masks]

theorem prepareBlock_work (B : Block n) : (prepareBlock B).work≤2500 := by
  obtain ⟨words,ms,_,checks,emitted⟩ := local_budget B
  have units : (prepareBlock B).work=localUnits B.address.length (Transmission.assignments B.address.length).length
      (masks B.address.length).length (tests B.table) (prepareBlock B).value.length := rfl
  rw [units,prepareBlock_value]
  calc
    _ ≤ localUnits 3 8 8 64 8 := local_mono B.small words ms checks emitted
    _ ≤ 2500 := by decide

def load : List (Block n)→Meter (List (Equation n))
  | [] => ⟨[],1⟩
  | B::bs =>
    let top := prepareBlock B
    let rest := load bs
    ⟨top.value++rest.value,top.work+rest.work+top.value.length+2⟩

theorem load_value (bs : List (Block n)) : (load bs).value=equations bs := by
  induction bs with
  | nil => rfl
  | cons B bs ih => simp [load,prepareBlock_value,ih,equations]

theorem load_work (bs : List (Block n)) : (load bs).work≤1+2510*bs.length := by
  induction bs with
  | nil => exact Nat.le_refl 1
  | cons B bs ih =>
    have top := prepareBlock_work B
    have size := (local_budget B).2.2.2.2
    simp only [load,prepareBlock_value,List.length_cons,Nat.mul_add]
    omega

def report (bs : List (Block n)) : Meter (Option (Vector Bool n)) :=
  let built := load bs
  let job := candidateReport built.value
  match job.value with
  | none => ⟨none,built.work+job.work+1⟩
  | some x =>
    let checked := validation bs x.get
    ⟨if checked.1 then some x else none,built.work+job.work+(8*checked.2+2*bs.length+1)⟩

def solverBound (n b : ℕ) := (1+2510*b)+gaussianBound n (8*b)+(8*(3*b)+2*b+1)

theorem solver_value (bs : List (Block n)) : (report bs).value.map Vector.get=solve bs := by
  unfold report solve run
  dsimp only
  rw [load_value,←candidate_value]
  cases eq : (candidateReport (equations bs)).value with
  | none => rfl
  | some v =>
    change (if (validation bs v.get).1 then some v else none).map Vector.get =
      if validates bs v.get then some v.get else none
    rw [(validation_cost bs v.get).1]
    cases h : validates bs v.get <;> rfl

theorem solver_work (bs : List (Block n)) : (report bs).work≤solverBound n bs.length := by
  have first := load_work bs
  have second := (gaussian_work (equations bs)).trans (gaussian_mono n (row_budget bs))
  unfold report solverBound
  dsimp only
  rw [load_value]
  cases eq : (candidateReport (equations bs)).value with
  | none => change _+_+1≤_; omega
  | some v =>
    have checked := (validation_cost bs v.get).2
    change _+_+(8*(validation bs v.get).2+2*bs.length+1)≤_
    omega

theorem solver_mono {n N b B : ℕ} (width : n≤N) (blocks : b≤B) : solverBound n b≤solverBound N B := by
  unfold solverBound gaussianBound pivotBound
  gcongr

end PhysicalPnp.ClauseLocalAffineWork
