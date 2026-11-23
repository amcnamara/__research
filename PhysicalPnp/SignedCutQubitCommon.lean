import PhysicalPnp.SignedCutQubitSpindle
import Mathlib.Data.Real.Sqrt

/-!
One normalized finite measurement of the five flagged-qubit preparations on
the spindle. The full classical outcome distributions obey a unit-disk
tradeoff on the two perpendicular rim chords. For qubit joint-measurement
tradeoffs see Busch and Heinosaari, https://arxiv.org/abs/0706.1415.
-/

namespace PhysicalPnp.SignedCutQubitCommon

open FlaggedQubit (Plane Effect UnitAxis dot)
open SignedCutSpindle (Vertex Bond ising)
open SignedCutQubitSpindle (rim axis length value bias target)
noncomputable section

/-- Summing affine effects gives the identity on each flag block. -/
structure Measurement (A : Type*) [Fintype A] where
  effect : A → Effect
  mass : ∀ f, ∑ o, (effect o).bias f = 1
  zsum : ∀ f, ∑ o, ((effect o).axis f).1 = 0
  xsum : ∀ f, ∑ o, ((effect o).axis f).2 = 0

variable {A : Type*} [Fintype A]

def law (M : Measurement A) (v : Vertex 3) (o : A) := value (M.effect o) v

def tv (M : Measurement A) (b : Bond 3) := (∑ o, bias (M.effect o) b)/2

theorem normalized (M : Measurement A) (v : Vertex 3) :
    (∀ o, 0 ≤ law M v o) ∧ ∑ o, law M v o = 1 := by
  refine ⟨fun o => (SignedCutQubitSpindle.band (M.effect o) v).1, ?_⟩
  rcases v with f | i
  · exact M.mass f
  · simp only [law, value, Sum.elim_inr, FlaggedQubit.rimValue, dot, ← Finset.sum_div,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, M.mass, M.zsum, M.xsum]
    ring

def contrast (e : Effect) (u : Plane) := dot (e.axis false) u - dot (e.axis true) u

def ratio (M : Measurement A) (i : Fin 3) := (∑ o, |contrast (M.effect o) (axis i)|)/2

theorem contrast_le (e : Effect) (u : Plane) (unit : UnitAxis u) :
    contrast e u ≤ e.bias false + e.bias true := by
  have one := (FlaggedQubit.opposite e false u unit).1
  have two := (e.allowed true u unit).1
  unfold contrast
  linarith

private theorem rim_difference (e : Effect) (i : Fin 3) :
    FlaggedQubit.rimValue e (rim i) - FlaggedQubit.rimValue e (rim (finRotate 3 i)) =
      length i / 2 * contrast e (axis i) := by
  fin_cases i
  · change FlaggedQubit.rimValue e (1,0)-FlaggedQubit.rimValue e (-1,0) = (2:ℝ)/2*contrast e (1,0)
    unfold FlaggedQubit.rimValue contrast dot
    dsimp only
    ring
  · change FlaggedQubit.rimValue e (-1,0)-FlaggedQubit.rimValue e (7/25,24/25) =
      (8/5:ℝ)/2*contrast e (-4/5,-3/5)
    unfold FlaggedQubit.rimValue contrast dot
    dsimp only
    ring
  · change FlaggedQubit.rimValue e (7/25,24/25)-FlaggedQubit.rimValue e (1,0) =
      (6/5:ℝ)/2*contrast e (-3/5,4/5)
    unfold FlaggedQubit.rimValue contrast dot
    dsimp only
    ring

theorem rim_tv (M : Measurement A) (i : Fin 3) :
    tv M (.inr (some i)) = (length i/2)*ratio M i := by
  change (∑ o, |FlaggedQubit.rimValue (M.effect o) (rim i) -
    FlaggedQubit.rimValue (M.effect o) (rim (finRotate 3 i))|)/2 = _
  have nonneg : 0 ≤ length i/2 := (half_pos (SignedCutQubitSpindle.length_pos i)).le
  simp only [rim_difference, abs_mul, abs_of_nonneg nonneg, ← Finset.mul_sum, ratio]
  ring

/-- The two columns are the unit chord directions BC and CA. -/
def basis (a b : ℝ) : Plane := (-4/5*a - 3/5*b, -3/5*a + 4/5*b)

theorem basis_unit {a b : ℝ} (unit : a^2+b^2=1) : UnitAxis (basis a b) := by
  unfold UnitAxis basis
  dsimp only
  nlinarith only [unit]

theorem contrast_basis (e : Effect) (a b : ℝ) : contrast e (basis a b) =
    a * contrast e (axis 1) + b * contrast e (axis 2) := by
  change contrast e (basis a b) = a*contrast e (-4/5,-3/5) + b*contrast e (-3/5,4/5)
  unfold contrast dot basis
  dsimp only
  ring

private def align (a x : ℝ) := if 0 ≤ x then a else -a

private theorem align_sq (a x : ℝ) : align a x ^ 2 = a^2 := by
  unfold align
  split <;> ring

private theorem align_mul (a x : ℝ) : align a x * x = a*|x| := by
  by_cases h : 0 ≤ x
  · simp [align, h, abs_of_nonneg h]
  · simp [align, h, abs_of_neg (lt_of_not_ge h)]

private theorem local_tangent (e : Effect) (a b : ℝ) (unit : a^2+b^2=1) :
    a*|contrast e (axis 1)| + b*|contrast e (axis 2)| ≤ e.bias false + e.bias true := by
  let u := align a (contrast e (axis 1))
  let v := align b (contrast e (axis 2))
  have sq : u^2+v^2=1 := by simpa only [u,v,align_sq] using unit
  have bound := contrast_le e (basis u v) (basis_unit sq)
  simpa only [contrast_basis,u,v,align_mul] using bound

theorem tangent (M : Measurement A) (a b : ℝ) (unit : a^2+b^2=1) :
    a*ratio M 1 + b*ratio M 2 ≤ 1 := by
  have bound := Finset.sum_le_sum (s := Finset.univ) fun o _ => local_tangent (M.effect o) a b unit
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, M.mass] at bound
  unfold ratio
  linarith only [bound]

theorem disk (M : Measurement A) : (ratio M 1)^2+(ratio M 2)^2 ≤ 1 := by
  let x := ratio M 1
  let y := ratio M 2
  change x^2+y^2 ≤ 1
  by_contra! excess
  let r := Real.sqrt (x^2+y^2)
  have pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have sq : r^2=x^2+y^2 := Real.sq_sqrt (by linarith)
  have unit : (x/r)^2+(y/r)^2=1 := by
    rw [div_pow, div_pow, ← add_div, ← sq, div_self (pow_ne_zero _ pos.ne')]
  have bound := tangent M (x/r) (y/r) unit
  change x/r*x + y/r*y ≤ 1 at bound
  have eq : x/r*x + y/r*y = r := by field_simp; nlinarith only [sq]
  rw [eq] at bound
  nlinarith only [sq, excess, pos, mul_nonneg (sub_nonneg.mpr bound) (show 0 ≤ 1+r by linarith)]

def delta : ℝ := (84-24*Real.sqrt 6)/125
def alpha : ℝ := 1 - 5*delta/4
def beta : ℝ := 1 - 5*delta/3

theorem delta_range : 1/5 < delta ∧ delta < 21/100 := by
  have s := Real.sq_sqrt (by norm_num : 0 ≤ (6 : ℝ))
  have pos := Real.sqrt_nonneg (6 : ℝ)
  unfold delta
  constructor <;> nlinarith

theorem optimal_circle : alpha^2+beta^2=1 := by
  unfold alpha beta delta
  nlinarith only [Real.sq_sqrt (by norm_num : 0 ≤ (6 : ℝ))]

theorem positive_axes : 0 < alpha ∧ 0 < beta := by
  unfold alpha beta
  constructor <;> linarith only [delta_range.2]

/-- At least one of the two orthogonal pairs loses the sharp minimax amount. -/
theorem shared_loss (M : Measurement A) :
    delta ≤ target (.inr (some 1)) - tv M (.inr (some 1)) ∨
    delta ≤ target (.inr (some 2)) - tv M (.inr (some 2)) := by
  rw [rim_tv,rim_tv]
  change delta ≤ (8/5:ℝ)/2 - (8/5:ℝ)/2*ratio M 1 ∨ delta ≤ (6/5:ℝ)/2 - (6/5:ℝ)/2*ratio M 2
  by_contra! small
  have x : alpha < ratio M 1 := by unfold alpha; linarith only [small.1]
  have y : beta < ratio M 2 := by unfold beta; linarith only [small.2]
  have violate := add_lt_add (mul_lt_mul_of_pos_left x positive_axes.1)
    (mul_lt_mul_of_pos_left y positive_axes.2)
  have upper := tangent M alpha beta optimal_circle
  nlinarith only [violate,upper,optimal_circle]

private theorem subset_formula (M : Measurement A) (S : Finset A) (f : Bool) (q : Plane) :
    (∑ o ∈ S, (M.effect o).bias f) +
      dot (∑ o ∈ S, ((M.effect o).axis f).1, ∑ o ∈ S, ((M.effect o).axis f).2) q =
      ∑ o ∈ S, ((M.effect o).bias f + dot ((M.effect o).axis f) q) := by
  simp only [dot, Finset.sum_add_distrib, ← Finset.sum_mul]

/-- Reporting membership in any group of outcomes gives a valid binary effect. -/
def coarse (M : Measurement A) (S : Finset A) : Effect where
  bias f := ∑ o ∈ S, (M.effect o).bias f
  axis f := (∑ o ∈ S, ((M.effect o).axis f).1, ∑ o ∈ S, ((M.effect o).axis f).2)
  allowed f q h := by
    rw [subset_formula]
    have pos (o : A) := ((M.effect o).allowed f q h).1
    have total : (∑ o, ((M.effect o).bias f + dot ((M.effect o).axis f) q)) = 1 := by
      simp [dot, Finset.sum_add_distrib, ← Finset.sum_mul, M.mass, M.zsum, M.xsum]
    exact ⟨Finset.sum_nonneg (fun o _ => pos o),
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun o _ _ => pos o)).trans_eq total⟩

theorem coarse_value (M : Measurement A) (S : Finset A) (v : Vertex 3) :
    value (coarse M S) v = ∑ o ∈ S, value (M.effect o) v := by
  rcases v with f | i
  · rfl
  · simp only [value, Sum.elim_inr, FlaggedQubit.rimValue, coarse, dot, ← Finset.sum_div,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]

/-- For each fixed pair the positive-likelihood-difference outcomes recover
its full total variation in one binary decision. -/
theorem tv_event (M : Measurement A) (b : Bond 3) :
    ∃ S : Finset A, tv M b = bias (coarse M S) b := by
  classical
  let l := (ising 3).left b
  let r := (ising 3).right b
  let d (o : A) := law M l o - law M r o
  let S := Finset.univ.filter (fun o => 0 ≤ d o)
  have zero : ∑ o, d o = 0 := by
    simp only [d, Finset.sum_sub_distrib, (normalized M l).2, (normalized M r).2, sub_self]
  have part (x : ℝ) : |x| = 2*(if 0 ≤ x then x else 0) - x := by
    by_cases h : 0 ≤ x
    · rw [abs_of_nonneg h, if_pos h]; ring
    · rw [abs_of_neg (lt_of_not_ge h), if_neg h]; ring
  have sum : (∑ o, |d o|) = 2*(∑ o ∈ S, d o) := by
    simp only [part, Finset.sum_sub_distrib, ← Finset.mul_sum, zero, sub_zero, S, Finset.sum_filter]
  have pos : 0 ≤ ∑ o ∈ S, d o := Finset.sum_nonneg fun o ho => (Finset.mem_filter.mp ho).2
  refine ⟨S, ?_⟩
  change (∑ o, |d o|)/2 = |value (coarse M S) l - value (coarse M S) r|
  rw [coarse_value, coarse_value, ← Finset.sum_sub_distrib]
  change (∑ o, |d o|)/2 = |∑ o ∈ S, d o|
  rw [sum, abs_of_nonneg pos]
  ring

theorem coarse_le (M : Measurement A) (b : Bond 3) (S : Finset A) :
    bias (coarse M S) b ≤ tv M b := by
  classical
  let l := (ising 3).left b
  let r := (ising 3).right b
  let d (o : A) := law M l o - law M r o
  have zero : (∑ o ∈ S, d o) + (∑ o ∈ Sᶜ, d o) = 0 := by
    rw [Finset.sum_add_sum_compl]
    simp only [d, Finset.sum_sub_distrib, (normalized M l).2, (normalized M r).2, sub_self]
  have opp : (∑ o ∈ Sᶜ, d o) = -(∑ o ∈ S, d o) := by linarith only [zero]
  have bound := add_le_add (Finset.abs_sum_le_sum_abs d S) (Finset.abs_sum_le_sum_abs d Sᶜ)
  rw [opp, abs_neg, Finset.sum_add_sum_compl] at bound
  change |value (coarse M S) l - value (coarse M S) r| ≤ (∑ o, |d o|)/2
  rw [coarse_value, coarse_value, ← Finset.sum_sub_distrib]
  change |∑ o ∈ S, d o| ≤ (∑ o, |d o|)/2
  linarith only [bound]

theorem best_event (M : Measurement A) (b : Bond 3) :
    IsGreatest (Set.range (fun S => bias (coarse M S) b)) (tv M b) := by
  obtain ⟨S, witness⟩ := tv_event M b
  exact ⟨⟨S, witness.symm⟩, fun _ ⟨T, eq⟩ => eq ▸ coarse_le M b T⟩

theorem tv_upper (M : Measurement A) (b : Bond 3) : tv M b ≤ target b := by
  obtain ⟨S, eq⟩ := tv_event M b
  exact eq.trans_le (SignedCutQubitSpindle.upper (coarse M S) b)

end
end PhysicalPnp.SignedCutQubitCommon
