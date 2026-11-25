import PhysicalPnp.FoldedSAT
import PhysicalPnp.FoldedSATEvaluatorScan

/-! Executable folded SAT point evaluation. Each point takes a single
forward sweep over the variable coordinates before the public CNF gates
read the stored values. Rational arithmetic and real arithmetic share the
same evaluator specification. -/

namespace PhysicalPnp.FoldedSAT.Evaluator

open RobustWitness (Formula Meter)
variable {K : Type*} [Field K] [LinearOrder K]

/-- The fold uses one
subtraction, two small multiplications and two minima. The decoder uses
one small multiplication, a subtraction, a minimum and a maximum. -/
private def stageWithHalf (half x : K) : Meter (K×K) :=
  ⟨(max 0 (min 1 (2*x-half)),fold x),9⟩

def stage (x : K) : Meter (K×K) := stageWithHalf (1/2) x

def coordinates (n : ℕ) (x : K) : Bank K K n :=
  let half : K := 1/2
  scan (stageWithHalf half) n x n

theorem tip (n : ℕ) (x : K) : (coordinates n x).tip=fold^[n] x := scan_tip ..

theorem cells (n : ℕ) (x : K) : (coordinates n x).cells.get=values n x :=
  funext (fun i=>scan_cell stage n x n i)

theorem coordinate_work (n : ℕ) (x : K) : (coordinates n x).work=12*n+2 := by
  have cost:=scan_work stage n x n 9 (fun _=>rfl)
  change (scan stage n x n).work=_
  omega

def report (F : Formula n) (x : K) : Meter K :=
  let bank := coordinates n x
  let result := RobustWitness.report F (bank.cells.get,bank.tip)
  ⟨result.value,bank.work+result.work+1⟩

theorem report_value (F : Formula n) (x : K) : (report F x).value=signal F x := by
  simp only [report,RobustWitness.report_value,cells,tip,signal]

theorem report_work (F : Formula n) (x : K) :
    (report F x).work=9+25*n+3*F.length+3*RobustWitness.literals F := by
  simp only [report,coordinate_work,RobustWitness.report_work]; omega

theorem prepared_work (w : Word) (x : K) :
    (report (RobustWitness.load w).source x).work≤21*(w.length+1) := by
  have d:=RobustWitness.dimension w
  have c:=RobustWitness.raw_work w ((fun _=>(0:K)),(0:K))
  rw [RobustWitness.report_work] at c
  rw [report_work]
  omega

/-- Prepare once for a single raw-file trial. Further trials may call
`report` on the same prepared formula. Malformed spellings use the
public loader's contradiction. -/
def raw (w : Word) (x : K) : Meter K :=
  let prepared := RobustWitness.prepare w
  let result := report prepared.value.source x
  ⟨result.value,prepared.work+result.work+1⟩

theorem raw_value (w : Word) (x : K) :
    (raw w x).value=signal (RobustWitness.load w).source x := by
  exact (report_value (RobustWitness.prepare w).value.source x).trans
    (congrArg (fun b : RobustWitness.Board=>signal b.source x) (RobustWitness.prepare_value w))

theorem raw_work (w : Word) (x : K) :
    (raw w x).work≤35*(w.length+1)^3+21*(w.length+1)+3 := by
  have a:=RobustWitness.prepare_work w
  have b:=prepared_work w x
  change (RobustWitness.prepare w).work+(report (RobustWitness.prepare w).value.source x).work+1≤_
  rw [RobustWitness.prepare_value]
  omega

end PhysicalPnp.FoldedSAT.Evaluator
