import PhysicalPnp.FoldedPulse
import PhysicalPnp.FoldedSATEvaluatorInteger

/-! Fixed-point point evaluation for the integrated circuit. All orbit
and clause gates use integers. The result at a/d has denominator 2d. -/
namespace PhysicalPnp.FoldedSAT.Pulse.Integer

open RobustWitness (Formula Meter)
open Evaluator.Fixed (coordinates ratio)
open private rowsMeter rows_work rows_value from PhysicalPnp.FoldedSATEvaluatorInteger

def report (F : Formula n) (d a : ℤ) : Meter ℤ :=
  let bank := coordinates d a n
  let score := rowsMeter (2*d) bank.cells (RobustWitness.program F)
  let tent := max 0 (min (4*bank.tip) (4*(d-bank.tip)))
  ⟨max 0 (min tent score.value), bank.work+score.work+8+(F.length+5*n+1)⟩

theorem exact_value {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (F : Formula n) {d : ℤ} (hd : 0 < d) (a : ℤ) :
    ratio (2*d) (report F d a).value = value F (ratio d a : K) := by
  let bank := coordinates d a n
  have h : 0 < 2*d := by omega
  have coord : (fun i => ratio (2*d) (bank.cells.get i)) = values n (ratio d a : K) :=
    funext (Evaluator.Fixed.cells hd a n)
  have sc : ratio (2*d) (rowsMeter (2*d) bank.cells (RobustWitness.program F)).value =
      RobustWitness.score F (values n (ratio d a : K)) := by
    rw [rows_value h,coord]
    rfl
  have scale (z : ℤ) : ratio (2*d) (4*z) = (2:K)*ratio d z := by
    unfold ratio
    push_cast
    have nonzero : (d:K) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
    ring
  have tip : ratio d bank.tip = fold^[n] (ratio d a : K) := Evaluator.Fixed.tip hd a n
  have zero : ratio (2*d) 0 = (0:K) := by simp [ratio]
  dsimp only [bank] at sc
  change ratio (2*d) (max 0 (min (max 0 (min (4*bank.tip) (4*(d-bank.tip)))) _)) = _
  simp only [Evaluator.Fixed.ratio_max h,Evaluator.Fixed.ratio_min h,zero,scale,
    Evaluator.Fixed.ratio_complement hd,tip,sc,value,height]

theorem work (F : Formula n) (d a : ℤ) :
    (report F d a).work = 12+26*n+3*F.length+3*RobustWitness.literals F := by
  simp only [report,Evaluator.Fixed.coordinate_work,rows_work,
    (RobustWitness.program_size F).1,(RobustWitness.program_size F).2]
  omega

theorem prepared_work (w : Word) (d a : ℤ) :
    (report (RobustWitness.load w).source d a).work ≤ 22*(w.length+1)+6 := by
  have c := RobustWitness.raw_work w ((fun _ => (0:ℚ)),0)
  have n := RobustWitness.dimension w
  rw [RobustWitness.report_work] at c
  rw [work]
  omega

theorem range (F : Formula n) {d : ℤ} (hd : 0 < d) (a : ℤ) :
    0 ≤ (report F d a).value ∧ (report F d a).value ≤ 2*d := by
  have valid := bounds F (ratio d a)
  rw [←exact_value (K:=ℝ) F hd a] at valid
  have pos : (0:ℝ) < ((2*d : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 < 2*d)
  obtain ⟨lo,hi⟩ := valid
  simp only [ratio,le_div_iff₀ pos,div_le_iff₀ pos,zero_mul,one_mul] at lo hi
  exact ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩

def raw (w : Word) (d a : ℤ) : Meter ℤ :=
  let board := RobustWitness.prepare w
  let pulse := report board.value.source d a
  ⟨pulse.value,board.work+pulse.work+1⟩

theorem raw_value (w : Word) {d : ℤ} (hd : 0 < d) (a : ℤ) :
    ratio (2*d) (raw w d a).value = value (RobustWitness.load w).source (ratio d a : ℝ) := by
  change ratio (2*d) (report (RobustWitness.prepare w).value.source d a).value = _
  rw [RobustWitness.prepare_value,exact_value _ hd]

theorem raw_work (w : Word) (d a : ℤ) :
    (raw w d a).work ≤ 35*(w.length+1)^3+22*(w.length+1)+9 := by
  have prep := RobustWitness.prepare_work w
  have eval := prepared_work w d a
  change (RobustWitness.prepare w).work+(report (RobustWitness.prepare w).value.source d a).work+1 ≤ _
  rw [RobustWitness.prepare_value]
  omega

end PhysicalPnp.FoldedSAT.Pulse.Integer
