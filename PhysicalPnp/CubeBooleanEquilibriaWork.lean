import PhysicalPnp.CubeBooleanEquilibriaGap
import Mathlib.Analysis.Normed.Group.Constructions

/-! A dimension-independent Lipschitz bound and an indexed evaluator over
rational or real coordinates. Both coordinate arrays are materialized. -/

namespace PhysicalPnp.CubeBooleanEquilibria

open CubeFaceZero
open RobustWitness (Formula load Meter)

private theorem clipped (a b : ℝ) : |saturate a - saturate b| ≤ 4*|a-b| := by
  have inner : |min 1 (4*a-3/2) - min 1 (4*b-3/2)| ≤ |(4*a-3/2)-(4*b-3/2)| := by
    simpa using (abs_min_sub_min_le_max (1:ℝ) (4*a-3/2) 1 (4*b-3/2))
  have outer := abs_max_sub_max_le_max (0:ℝ) (min 1 (4*a-3/2)) 0 (min 1 (4*b-3/2))
  calc |saturate a - saturate b| ≤ |min 1 (4*a-3/2) - min 1 (4*b-3/2)| := by simpa [saturate] using outer
       _ ≤ |(4*a-3/2)-(4*b-3/2)| := inner
       _ = 4*|a-b| := by rw [show (4*a-3/2)-(4*b-3/2) = 4*(a-b) by ring, abs_mul]; norm_num

theorem error (F : Formula n) (x y : Cube (n+1)) {δ : ℝ} (hδ : 0 ≤ δ)
    (coords : ∀ i, |x.val i - y.val i| ≤ δ) (j : Fin (n+1)) :
    |field F x j - field F y j| ≤ 10*δ := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · have states (i : Fin n) : |state x i - state y i| ≤ 4*δ :=
      (clipped _ _).trans (mul_le_mul_of_nonneg_left (coords i.castSucc) (by norm_num))
    have score := abs_le.mp (RobustWitness.score_error F _ _ (by positivity) states)
    obtain ⟨lo,hi⟩ := abs_le.mp (coords (Fin.last n))
    simp only [field,Fin.lastCases_last]
    apply abs_le.mpr
    constructor <;> linarith [score.1,score.2]
  · have inner := abs_abs_sub_abs_le_abs_sub (x.val i.castSucc-1/2) (y.val i.castSucc-1/2)
    rw [sub_sub_sub_cancel_right] at inner
    obtain ⟨lo,hi⟩ := abs_le.mp (inner.trans (coords i.castSucc))
    simp only [field,Fin.lastCases_castSucc,splitValue]
    apply abs_le.mpr
    constructor <;> linarith

theorem lipschitz (F : Formula n) : LipschitzWith 10 (field F) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  rw [Real.dist_eq]
  apply error _ _ _ dist_nonneg
  intro j
  simpa [Real.dist_eq] using (dist_le_pi_dist x.val y.val j)

section Evaluator

variable {K : Type*} [Field K] [LinearOrder K]

/-- Indexed scalar-operation budget. Each pass includes scalar loads,
arithmetic, clipping or absolute value, and one array write per base
coordinate. The clause reader uses the stored saturated array. -/
def report (F : Formula n) (x : Fin (n+1) → K) : Meter (Vector K (n+1)) :=
  let sat := Vector.ofFn (fun i : Fin n => max 0 (min 1 (4*x i.castSucc-3/2)))
  let signal := RobustWitness.report F (fun i => sat.get i, (0 : K))
  let height := (signal.value-1)/2 + 2*x (Fin.last n)
  let output := Vector.ofFn (Fin.lastCases height (fun i : Fin n => 8*|x i.castSucc-1/2|-2))
  ⟨output,signal.work+16*(n+1)+9⟩

theorem work (w : Word) (x : Fin ((load w).names+1) → K) :
    (report (load w).source x).work ≤ 25*(w.length+1)+9 := by
  dsimp only [report]
  have dim := RobustWitness.dimension w
  have cost := RobustWitness.raw_work w
    (fun i => (Vector.ofFn (fun j : Fin (load w).names => max 0 (min 1 (4*x j.castSucc-3/2)))).get i, (0 : K))
  omega

end Evaluator

private theorem lookup {T : Type} (f : Fin n → T) (i : Fin n) : (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  simp

theorem report_value (F : Formula n) (x : Cube (n+1)) (j : Fin (n+1)) :
    (report F x.val).value.get j = field F x j := by
  simp only [report,lookup,RobustWitness.report_value]
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [field,Fin.lastCases_last,RobustWitness.field,Prod.fst,Prod.snd,state,saturate]
    change (3 - 4*RobustWitness.score F (state x) + 2*0 - 1)/2 + 2*x.val (Fin.last n) =
      2*x.val (Fin.last n)+1-2*RobustWitness.score F (state x)
    ring
  · simp [field,splitValue]

end PhysicalPnp.CubeBooleanEquilibria
