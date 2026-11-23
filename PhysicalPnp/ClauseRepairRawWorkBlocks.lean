import PhysicalPnp.ClauseRepairRaw
import PhysicalPnp.ClauseLocalAffineWork

/-! The filtered search checks consistency for each candidate local row.
Its forward Gaussian pass uses the same indexed-record ledger as the final
solver. Only the final pass performs back substitution and validates a
global Boolean word. -/
namespace PhysicalPnp.ClauseRepairRawWork

open ClauseEnergyPolynomial (Meter)
open ClauseLocalAffine (Bits Block Equation equations lhs rhs)
open ClauseRepairRaw (Method)
open ClauseLocalAffineWork (gaussianBound solverBound)

/-- A consistency query builds the dense matrix and its syndrome vector. -/
def probe (es : List (Equation n)) : Meter Bool :=
  let d := ParityBasis.Dense.report (lhs es)
  let s := ParityBasis.Dense.run d.plan (rhs es)
  ⟨decide (s.value=Vector.replicate d.plan.checks false),
    ClauseLocalAffineWork.prepare n es+ClauseLocalAffineWork.pivotUnits d+s.work+(3*es.length+3)⟩

theorem probe_value (es : List (Equation n)) : (probe es).value=(ClauseAffineFilter.probe es).value := rfl

theorem probe_work (es : List (Equation n)) : (probe es).work≤gaussianBound n es.length := by
  apply le_trans _ (ClauseLocalAffineWork.gaussian_work es)
  unfold probe ClauseLocalAffineWork.candidateReport
  dsimp only
  split <;> dsimp only <;> omega

def rowCheck (es : List (Equation n)) (B : Block n) (y : Bits B.address.length) : Meter Bool :=
  if B.table.get y then
    let q := probe (es++ClauseAffineFilter.pins B y)
    ⟨q.value,q.work+es.length+3*B.address.length+2⟩
  else ⟨false,B.address.length+1⟩

def rebuild (es : List (Equation n)) (B : Block n) : Meter (Block n) :=
  let q := ClauseAffineFilter.buildTable B.address.length (rowCheck es B)
  ⟨{B with table:=q.value},q.work+1⟩

theorem rebuild_value (es : List (Equation n)) (B : Block n) :
    (rebuild es B).value=(ClauseAffineFilter.blockJob es B).value := by
  change { B with table:=_ }= { B with table:=_ }
  congr 1
  rw [ClauseAffineFilter.table_value,ClauseAffineFilter.table_value]
  congr 1
  funext x
  cases eq : B.table.get x <;> simp [rowCheck,ClauseAffineFilter.rowJob,eq,probe_value]

def blockBound (n t : ℕ) := 8*(gaussianBound n (t+3)+t+13)

theorem rebuild_work (es : List (Equation n)) (B : Block n) :
    (rebuild es B).work≤blockBound n es.length := by
  have small := B.small
  have count : 2^B.address.length≤8 := Nat.pow_le_pow_right (by decide) small
  have localWork (y : Bits B.address.length) :
      (rowCheck es B y).work≤gaussianBound n (es.length+3)+es.length+11 := by
    unfold rowCheck
    split
    · have q := probe_work (es++ClauseAffineFilter.pins B y)
      rw [List.length_append,ClauseAffineFilter.pins_size] at q
      have cap := ClauseLocalAffineWork.gaussian_mono n (Nat.add_le_add_left small es.length)
      change (probe _).work+es.length+3*B.address.length+2≤_
      omega
    · change B.address.length+1≤_
      omega
  exact (ClauseAffineFilter.table_work B.address.length _ (rowCheck es B) localWork).trans (by
    unfold blockBound
    gcongr)

def screen (es : List (Equation n)) : List (Block n)→Meter (List (Block n))
  | [] => ⟨[],1⟩
  | b::bs =>
    let head := rebuild es b
    let tail := screen es bs
    ⟨head.value::tail.value,head.work+tail.work+1⟩

theorem screen_value (es : List (Equation n)) (bs : List (Block n)) :
    (screen es bs).value=(ClauseAffineFilter.run es bs).value := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [screen,ClauseAffineFilter.run,rebuild_value,ih]

theorem screen_work (es : List (Equation n)) (bs : List (Block n)) :
    (screen es bs).work≤1+bs.length*(blockBound n es.length+1) := by
  induction bs with
  | nil => simp [screen]
  | cons b bs ih =>
    have cost := rebuild_work es b
    simp only [screen,List.length_cons,Nat.succ_mul]
    omega

/-- Either method returns an eager Boolean vector. The filtered method
constructs the original equations once for all probes and rebuilds them
once from the surviving local rows. -/
def blocks (method : Method) (bs : List (Block n)) : Meter (Option (Vector Bool n)) :=
  match method with
  | .linear =>
    let job := ClauseLocalAffineWork.report bs
    ⟨job.value,job.work⟩
  | .filtered =>
    let es := ClauseLocalAffineWork.load bs
    let refined := screen es.value bs
    let job := ClauseLocalAffineWork.report refined.value
    ⟨job.value,es.work+refined.work+job.work+1⟩

theorem blocks_value (method : Method) (bs : List (Block n)) :
    (blocks method bs).value.map Vector.get=method.tryBlocks bs := by
  cases method with
  | linear => exact ClauseLocalAffineWork.solver_value bs
  | filtered =>
    simp only [blocks,ClauseLocalAffineWork.load_value,screen_value]
    exact ClauseLocalAffineWork.solver_value (ClauseAffineFilter.refineBlocks bs)

def blocksBound (method : Method) (n b : ℕ) :=
  match method with
  | .linear => solverBound n b
  | .filtered => (1+2510*b)+(1+b*(blockBound n (8*b)+1))+solverBound n b+1

theorem blocks_work (method : Method) (bs : List (Block n)) :
    (blocks method bs).work≤blocksBound method n bs.length := by
  cases method with
  | linear => exact ClauseLocalAffineWork.solver_work bs
  | filtered =>
    have built := ClauseLocalAffineWork.load_work bs
    have filtered := screen_work (equations bs) bs
    have produced := ClauseLocalAffineWork.solver_work (ClauseAffineFilter.refineBlocks bs)
    rw [ClauseAffineFilter.refined_length] at produced
    have small : blockBound n (equations bs).length≤blockBound n (8*bs.length) := by
      have h := ClauseLocalAffine.row_budget bs
      unfold blockBound gaussianBound ClauseLocalAffineWork.pivotBound
      gcongr
    have bound := Nat.mul_le_mul_left bs.length (Nat.add_le_add_right small 1)
    simp only [blocks,ClauseLocalAffineWork.load_value,screen_value,blocksBound]
    change _+_+(ClauseLocalAffineWork.report (ClauseAffineFilter.refineBlocks bs)).work+1≤_
    omega

theorem blocks_mono (method : Method) {n N b B : ℕ} (width : n≤N) (count : b≤B) :
    blocksBound method n b≤blocksBound method N B := by
  cases method with
  | linear => exact ClauseLocalAffineWork.solver_mono width count
  | filtered =>
    have h := ClauseLocalAffineWork.solver_mono width count
    simp only [blocksBound]
    unfold blockBound gaussianBound ClauseLocalAffineWork.pivotBound
    gcongr

end PhysicalPnp.ClauseRepairRawWork
