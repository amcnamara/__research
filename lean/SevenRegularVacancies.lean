import Mathlib.Tactic

noncomputable section

/- The fourth boundary sector survives cutting an edge. Estimate the joint
   vacancy by changing the opposite attachment once, before restoring the
   conflict. All statements below are over the reals. -/
namespace SevenRegularVacancies

def R : ℝ := 4/5
def S : ℝ := 58^3 / (58^3 + 43^3)
def t : ℝ := S/R
def fill (v : ℝ) := v / (R + (1-R)*v)
def vacant (p q b : ℝ) := (b*(t+(1-t)*q)-t*p)/(1-t)
def ratio (p q b : ℝ) := (p+q+(R-2)*vacant p q b)/R

theorem cap (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
    fill (x/(x+y)) = x/(x+R*y) := by
  unfold fill
  have r₀ : 0 < R := by norm_num [R]
  have r₁ : 0 ≤ 1-R := by norm_num [R]
  have z : 0 < R + (1-R)*(x/(x+y)) := by positivity
  rw [div_eq_div_iff z.ne' (show 0 < x+R*y by positivity).ne']
  field_simp
  left
  ring

theorem cap_error (v w e : ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (he : |v-w| ≤ e) : |fill v - fill w| ≤ 5*e/4 := by
  have ep := (abs_nonneg _).trans he
  let a := R + (1-R)*v
  let b := R + (1-R)*w
  have pa : 4/5 ≤ a := by dsimp [a,R]; linarith
  have pb : 4/5 ≤ b := by dsimp [b,R]; linarith
  have a₀ : 0 < a := lt_of_lt_of_le (by norm_num) pa
  have b₀ : 0 < b := lt_of_lt_of_le (by norm_num) pb
  have lo : 16/25 ≤ a*b := by
    linarith only [mul_le_mul pa pb (by norm_num) a₀.le]
  change |v/a - w/b| ≤ _
  rw [div_sub_div _ _ a₀.ne' b₀.ne',
    show v*b-a*w = R*(v-w) by dsimp [a,b]; ring,
    abs_div, abs_mul, abs_of_pos (mul_pos a₀ b₀), abs_of_pos (by norm_num [R] : 0 < R),
    div_le_iff₀ (mul_pos a₀ b₀)]
  unfold R
  linarith only [he, mul_le_mul_of_nonneg_right lo ep]

/-- p and q are the vacancies with both R caps. b is the first
    vacancy with the cap on the second port changed to S. -/
theorem recover (A B C D Z p q b : ℝ) (hZ : Z = A+R*(B+C)+R^2*D)
    (pa : 0 < A) (pb : 0 ≤ B) (pc : 0 ≤ C) (pd : 0 ≤ D)
    (hp : p*Z = A+R*C) (hq : q*Z = A+R*B)
    (hb : b*(A+R*B+S*C+R*S*D) = A+S*C) :
    vacant p q b = A/Z ∧ ratio p q b = (A+B+C)/Z := by
  have r₀ : 0 < R := by norm_num [R]
  have z₀ : 0 < Z := by rw [hZ]; positivity
  have h₀ : 0 < 1-t := by norm_num [t,S,R]
  have mix : (t+(1-t)*q)*Z = A+R*B+S*C+R*S*D := by
    rw [add_mul, mul_assoc (1-t), hq, hZ]
    norm_num [t,R,S]
    ring
  have hit : vacant p q b * Z = A := by
    unfold vacant
    rw [div_mul_eq_mul_div, div_eq_iff h₀.ne', sub_mul, mul_assoc, mix, hb, mul_assoc, hp]
    norm_num [t,R,S]
    ring
  refine ⟨(eq_div_iff z₀.ne').mpr hit, (eq_div_iff z₀.ne').mpr ?_⟩
  unfold ratio
  rw [div_mul_eq_mul_div, div_eq_iff r₀.ne', add_mul, add_mul, hp, hq, mul_assoc, hit]
  ring

theorem range (A B C D Z : ℝ) (hZ : Z = A+R*(B+C)+R^2*D)
    (pa : 0 < A) (pb : 0 ≤ B) (pc : 0 ≤ C) (pd : 0 ≤ D)
    (ad : D ≤ A) :
    1/4 ≤ (A+B+C)/Z ∧ (A+B+C)/Z ≤ 5/4 := by
  have r₀ : 0 < R := by norm_num [R]
  have z₀ : 0 < Z := by rw [hZ]; positivity
  rw [le_div_iff₀ z₀, div_le_iff₀ z₀]
  unfold R at hZ
  constructor <;> linarith

theorem stable (p q b p' q' b' e : ℝ)
    (fq : 0 ≤ q) (gq : q ≤ 1) (fb : 0 ≤ b') (gb : b' ≤ 1)
    (dp : |p-p'| ≤ e) (dq : |q-q'| ≤ e) (db : |b-b'| ≤ e) :
    |vacant p q b - vacant p' q' b'| ≤ 18*e ∧
    |ratio p q b - ratio p' q' b'| ≤ 30*e := by
  have ep := (abs_nonneg _).trans dp
  have t₀ : 0 ≤ t := by norm_num [t,S,R]
  have t₁ : 0 < 1-t := by norm_num [t,S,R]
  have m₀ : 0 ≤ t+(1-t)*q := by positivity
  have m₁ : t+(1-t)*q ≤ 1 := by linarith only [mul_le_mul_of_nonneg_left gq t₁.le]
  have mixed := mul_le_mul_of_nonneg_right (abs_le.mp db).1 m₀
  have mixed' := mul_le_mul_of_nonneg_right (abs_le.mp db).2 m₀
  have h₁ : 0 ≤ (1-t)*b' := by positivity
  have h₂ : (1-t)*b' ≤ 1-t := by simpa using mul_le_mul_of_nonneg_left gb t₁.le
  have h₃ := mul_le_mul_of_nonneg_left (abs_le.mp dq).1 h₁
  have h₄ := mul_le_mul_of_nonneg_left (abs_le.mp dq).2 h₁
  have h₅ := mul_le_mul_of_nonneg_left (abs_le.mp dp).1 t₀
  have h₆ := mul_le_mul_of_nonneg_left (abs_le.mp dp).2 t₀
  have scaled : (vacant p q b - vacant p' q' b')*(1-t) =
      (b-b')*(t+(1-t)*q) + (1-t)*b'*(q-q') - t*(p-p') := by
    unfold vacant
    rw [sub_mul, div_mul_cancel₀ _ t₁.ne', div_mul_cancel₀ _ t₁.ne']
    ring
  have h : |(vacant p q b - vacant p' q' b')*(1-t)| ≤ 2*e := by
    rw [scaled, abs_le]
    constructor <;> linarith only [mixed, mixed', h₃, h₄, h₅, h₆,
      mul_le_mul_of_nonneg_right m₁ ep, mul_le_mul_of_nonneg_right h₂ ep]
  have eq : 2 ≤ 18*(1-t) := by norm_num [t,S,R]
  rw [abs_mul, abs_of_pos t₁] at h
  have joint : |vacant p q b - vacant p' q' b'| ≤ 18*e := by
    apply le_of_mul_le_mul_right _ t₁
    linarith only [h,mul_le_mul_of_nonneg_right eq ep]
  refine ⟨joint,?_⟩
  unfold ratio R
  rw [abs_le] at dp dq joint ⊢
  constructor <;> linarith only [dp.1, dp.2, dq.1, dq.2, joint.1, joint.2, ep]

#print axioms cap
#print axioms cap_error
#print axioms recover
#print axioms range
#print axioms stable

end SevenRegularVacancies
