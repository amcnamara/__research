import PhysicalPnp.ClausePairProbe

/-! A full two-polarity scan with a shared table of results. Charges include
the public restriction, at most three literal-position inspections per
residual row, at most two emitted pair records per row, and the signed solver's
existing table access count. -/
namespace PhysicalPnp.ClausePairProbe

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open GroundReadoutBinary (Clause)
open ClauseEnergyPolynomial (Meter)
open ClausePairBlindRestriction (restrict)

/-- A row inspects at most three literal positions and attaches at most two
output records. Seven unit operations include case dispatch and list links. -/
private def makeRows (i : Fin n) : Formula n → Meter (List (Clause n))
  | [] => ⟨[],1⟩
  | c::cs =>
    let tail := makeRows i cs
    ⟨lower i c ++ tail.value,7+tail.work⟩

private theorem make_value (i : Fin n) (R : Formula n) :
    (makeRows i R).value=R.flatMap (lower i) := by
  induction R with
  | nil => rfl
  | cons c R ih => simp [makeRows,ih]

private theorem make_work (i : Fin n) (R : Formula n) :
    (makeRows i R).work=7*R.length+1 := by
  induction R with
  | nil => rfl
  | cons c R ih => simp only [makeRows,ih,List.length_cons,Nat.mul_succ]; omega

def probeReport (F : Formula n) (i : Fin n) (b : Bool) : Meter Bool :=
  let residual := ClausePairBlindRestriction.report F i b
  let rows := makeRows i residual.value
  let solved := GroundReadoutBinarySolver.metered (((i,b),(i,b))::rows.value)
  ⟨solved.value.isNone,residual.work+rows.work+solved.steps+3⟩

theorem probe_value (F : Formula n) (i : Fin n) (b : Bool) :
    (probeReport F i b).value=impossible F i b := by
  simp [probeReport,ClausePairBlindRestriction.report_value,make_value,GroundReadoutBinarySolver.metered_solve,
    impossible,candidate,system]

def probeBudget (n clauses literalsAndClauses : ℕ) :=
  4*literalsAndClauses+7*clauses+binaryBudget n clauses+5

theorem probe_work (F : Formula n) (i : Fin n) (b : Bool) :
    (probeReport F i b).work≤probeBudget n F.length (LocalCNF.records F) := by
  let R := restrict F i b
  have len : R.length≤F.length := List.length_filterMap_le ..
  have parsing := ClausePairBlindRestriction.report_work F i b
  have monotone : binaryBudget n R.length≤binaryBudget n F.length := by unfold binaryBudget; gcongr
  have solver := (binary_work R i b).trans monotone
  simp only [probeReport,ClausePairBlindRestriction.report_value,make_value,make_work]
  change (ClausePairBlindRestriction.report F i b).work+(7*R.length+1)+
    GroundReadoutBinarySolver.work (system R i b)+3≤_
  unfold probeBudget
  omega

/-- Both polarity tests run once per enumerated site. Scoring and the returned
bits reuse the same vectors of completed reports. -/
def scanReport (F : Formula n) : Meter (Vector (Bool×Bool) n) :=
  let results := Vector.ofFn (fun i=>(probeReport F i false,probeReport F i true))
  ⟨results.map (fun p=>(p.1.value,p.2.value)),
    1+∑ i : Fin n,((results.get i).1.work+(results.get i).2.work+3)⟩

theorem scan_value (F : Formula n) : (scanReport F).value=scan F := by
  ext i hi <;> simp [scanReport,scan,probe_value]

theorem scan_work (F : Formula n) :
    (scanReport F).work≤1+n*(2*probeBudget n F.length (LocalCNF.records F)+3) := by
  change 1+_≤1+_
  apply Nat.add_le_add_left
  let B := probeBudget n F.length (LocalCNF.records F)
  calc
    _ ≤ ∑ _ : Fin n,(2*B+3) := Finset.sum_le_sum (fun i _=>by
      change ((Vector.ofFn (fun j : Fin n=>(probeReport F j false,probeReport F j true))).get i).1.work+
        ((Vector.ofFn (fun j : Fin n=>(probeReport F j false,probeReport F j true))).get i).2.work+3≤2*B+3
      have computed : (Vector.ofFn (fun j : Fin n=>(probeReport F j false,probeReport F j true))).get i=
          (probeReport F i false,probeReport F i true) := by simp [Vector.get]
      rw [computed]
      change (probeReport F i false).work+(probeReport F i true).work+3≤2*B+3
      have left : (probeReport F i false).work≤B := probe_work F i false
      have right : (probeReport F i true).work≤B := probe_work F i true
      omega)
    _ = _ := by simp [B]

end PhysicalPnp.ClausePairProbe
