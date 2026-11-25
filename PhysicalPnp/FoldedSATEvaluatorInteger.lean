import PhysicalPnp.FoldedSATEvaluatorFixed

/-! A division-free integer implementation of the complete folded field.
The public denominator is fixed throughout a trial. On the unit interval
the returned signed numerator lies between `-2*d` and `10*d`. -/
namespace PhysicalPnp.FoldedSAT.Evaluator.Fixed

open Std.Sat
open RobustWitness (Formula Meter)

private def literal (scale : ℤ) (bank : Vector ℤ n) (l : Fin n×Bool) :=
  if l.2 then bank.get l.1 else scale-bank.get l.1

private def rowMeter (scale : ℤ) (bank : Vector ℤ n) : CNF.Clause (Fin n)→Meter ℤ
  | [] => ⟨0,1⟩
  | l::ls =>
    let rest := rowMeter scale bank ls
    ⟨max (literal scale bank l) rest.value,rest.work+3⟩

private def rowsMeter (scale : ℤ) (bank : Vector ℤ n) : Formula n→Meter ℤ
  | [] => ⟨scale,1⟩
  | c::cs =>
    let row := rowMeter scale bank c
    let rest := rowsMeter scale bank cs
    ⟨min row.value rest.value,row.work+rest.work+1⟩

/-- Integer gates charge small-constant products, comparisons, additions,
subtractions, indexed stores and loads. The extra six output operations
compute the common scale and the scaled affine output. -/
def report (F : Formula n) (d a : ℤ) : Meter ℤ :=
  let bank := coordinates d a n
  let scale := 2*d
  let score := rowsMeter scale bank.cells (RobustWitness.program F)
  ⟨3*scale-4*score.value+4*bank.tip,bank.work+score.work+6+(F.length+5*n+1)⟩

section Semantics
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem row_value {scale : ℤ} (pos : 0<scale) (bank : Vector ℤ n) (c : CNF.Clause (Fin n)) :
    ratio scale (rowMeter scale bank c).value =
      RobustWitness.row c (fun i=>ratio scale (bank.get i) : Fin n→K) := by
  induction c with
  | nil => simp [rowMeter,ratio,RobustWitness.row]
  | cons l ls ih =>
    simp only [rowMeter,RobustWitness.row,ratio_max pos,ih]
    obtain ⟨i,b⟩:=l
    cases b <;> simp [literal,RobustWitness.literal,ratio_complement pos]

private theorem rows_value {scale : ℤ} (pos : 0<scale) (bank : Vector ℤ n) (F : Formula n) :
    ratio scale (rowsMeter scale bank F).value =
      RobustWitness.conjunction F (fun i=>ratio scale (bank.get i) : Fin n→K) := by
  induction F with
  | nil => exact ratio_unit pos
  | cons c cs ih => simp only [rowsMeter,RobustWitness.conjunction,ratio_min pos,row_value pos,ih]

theorem report_exact (F : Formula n) {d : ℤ} (hd : 0<d) (a : ℤ) :
    ratio (2*d) (report F d a).value=signal F (ratio d a : K) := by
  let bank := coordinates d a n
  let z := (rowsMeter (2*d) bank.cells (RobustWitness.program F)).value
  have coord : (fun i=>ratio (2*d) (bank.cells.get i))=values n (ratio d a : K) := funext (cells hd a n)
  have score : ratio (2*d) z=RobustWitness.score F (values n (ratio d a : K)) := by
    change ratio (2*d) (rowsMeter _ bank.cells _).value=_
    rw [rows_value (by omega : 0<2*d),coord]
    rfl
  have affine : ratio (2*d) (3*(2*d)-4*z+4*bank.tip) =
      (3:K)-4*ratio (2*d) z+2*ratio d bank.tip := by
    unfold ratio
    push_cast
    have nonzero : (d:K)≠0:=by exact_mod_cast hd.ne'
    field_simp
    ring
  change ratio (2*d) (3*(2*d)-4*z+4*bank.tip)=_
  rw [affine,score,show ratio d bank.tip=fold^[n] (ratio d a : K) from tip hd a n]
  rfl

end Semantics

private theorem row_work (s : ℤ) (bank : Vector ℤ n) (c : CNF.Clause (Fin n)) :
    (rowMeter s bank c).work=3*c.length+1 := by
  induction c with
  | nil => rfl
  | cons l ls ih => simp only [rowMeter,ih,List.length_cons]; omega

private theorem rows_work (s : ℤ) (bank : Vector ℤ n) (F : Formula n) :
    (rowsMeter s bank F).work=2*F.length+3*RobustWitness.literals F+1 := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    have lit : RobustWitness.literals (c::cs)=c.length+RobustWitness.literals cs:=rfl
    simp only [rowsMeter,row_work,ih,lit,List.length_cons]; omega

theorem report_work (F : Formula n) (d a : ℤ) :
    (report F d a).work=10+26*n+3*F.length+3*RobustWitness.literals F := by
  simp only [report,coordinate_work,rows_work,(RobustWitness.program_size F).1,(RobustWitness.program_size F).2]
  omega

private theorem literals_range (s : ℤ) (bank : Vector ℤ n) (good : ∀i,0≤bank.get i ∧ bank.get i≤s)
    (l : Fin n×Bool) : 0≤literal s bank l ∧ literal s bank l≤s := by
  have h:=good l.1
  cases bit:l.2 <;> simp only [literal,bit,Bool.false_eq_true,↓reduceIte] <;> omega

private theorem row_range {s : ℤ} (hs : 0≤s) (bank : Vector ℤ n) (good : ∀i,0≤bank.get i ∧ bank.get i≤s)
    (c : CNF.Clause (Fin n)) : 0≤(rowMeter s bank c).value ∧ (rowMeter s bank c).value≤s := by
  induction c with
  | nil => exact ⟨le_rfl,hs⟩
  | cons l ls ih =>
    exact ⟨ih.1.trans (le_max_right ..),max_le (literals_range s bank good l).2 ih.2⟩

private theorem rows_range {s : ℤ} (hs : 0≤s) (bank : Vector ℤ n) (good : ∀i,0≤bank.get i ∧ bank.get i≤s)
    (F : Formula n) : 0≤(rowsMeter s bank F).value ∧ (rowsMeter s bank F).value≤s := by
  induction F with
  | nil => exact ⟨hs,le_rfl⟩
  | cons c cs ih =>
    exact ⟨le_min (row_range hs bank good c).1 ih.1,(min_le_right ..).trans ih.2⟩

theorem numerator_range (F : Formula n) {d a : ℤ} (lo : 0≤a) (hi : a≤d) :
    -(2*d)≤(report F d a).value ∧ (report F d a).value≤10*d := by
  let bank:=coordinates d a n
  let z:=(rowsMeter (2*d) bank.cells (RobustWitness.program F)).value
  have head : 0≤bank.tip ∧ bank.tip≤d:=tip_range lo hi n
  have energy : 0≤z ∧ z≤2*d:=rows_range (by omega) _ (cell_range (lo.trans hi) a n) _
  change -(2*d)≤3*(2*d)-4*z+4*bank.tip ∧ 3*(2*d)-4*z+4*bank.tip≤10*d
  omega

/-- A query on the dyadic grid with `q` fractional bits gives an exact
output on the grid with `q+1` fractional bits. At most `q+4` magnitude
bits and a sign suffice for the returned numerator. -/
theorem dyadic (F : Formula n) (q a : ℕ) (inside : a≤2^q) :
    (report F (2^q) a).value.natAbs.size≤q+4 ∧
    (∀ K : Type*, [Field K] → [LinearOrder K] → [IsStrictOrderedRing K] →
      ratio (2^(q+1)) (report F (2^q) a).value=signal F (ratio (2^q) a : K)) := by
  have pos : 0<(2:ℤ)^q:=by positivity
  have high : (a:ℤ)≤(2:ℤ)^q:=by exact_mod_cast inside
  have range:=numerator_range F (by exact_mod_cast Nat.zero_le a) high
  have bound : ((report F (2^q) a).value.natAbs : ℤ)≤10*(2:ℤ)^q := by
    rw [Int.natCast_natAbs]
    exact abs_le.mpr ⟨by omega,range.2⟩
  constructor
  · apply Nat.size_le.mpr
    have natBound : (report F (2^q) a).value.natAbs≤10*2^q:=by exact_mod_cast bound
    have nzNat : 0<(2:ℕ)^q := by positivity
    rw [pow_add]
    norm_num
    omega
  · intro K instField instOrder instOrdered
    simpa only [pow_succ,mul_comm] using (report_exact (K:=K) F pos (a:ℤ))

end PhysicalPnp.FoldedSAT.Evaluator.Fixed
