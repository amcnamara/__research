import Mathlib.Tactic

/-! The weighted test at fixed forward and reverse dimensions, and the
spectral clipping estimates for extracting a shared pair. -/

namespace PairedNameThreshold

/-- The harmonic minorant after scaling x=f/r, y=g/r, t=r/D.
The zero denominator at x=y=0 is handled before clearing fractions. -/
theorem harmonic (x y t : ℝ) (xp : 0 ≤ x) (yp : 0 ≤ y)
    (tp : 0 < t) (ts : t ≤ 1/4) (cap : t*x ≤ 1) (live : 0 < x+(1-t)*y) :
    let p := (x*y+1-t*x)*(x+(1-t)*y) - (2-t)^2*x*y
    0 ≤ p ∧ (p = 0 ↔ (x = 1 ∧ y = 1) ∨ (t*x = 1 ∧ y = 0)) := by
  intro p
  let a := x*(1-t)
  let b := x^2-(4-3*t)*x+1-t
  let c := x*(1-t*x)
  have shape : p = a*y^2+b*y+c := by unfold p a b c; ring
  have hp : 0 < 1-t := by linarith
  have ap : 0 ≤ a := mul_nonneg xp hp.le
  have cp : 0 ≤ c := mul_nonneg xp (sub_nonneg.mpr cap)
  suffices h : 0 ≤ p ∧ (p = 0 → (x = 1 ∧ y = 1) ∨ (t*x = 1 ∧ y = 0)) by
    refine ⟨h.1, h.2, ?_⟩
    rintro (⟨rfl,rfl⟩|⟨hh,rfl⟩)
    · unfold p; ring
    · simp [p,hh]
  rcases xp.eq_or_lt with hx|hx
  · subst x
    have h : 0 < p := by simpa [p] using live
    exact ⟨h.le, fun z => False.elim (h.ne' z)⟩
  have ha : 0 < a := mul_pos hx hp
  by_cases hb : 0 ≤ b
  · rw [shape]
    have z := mul_nonneg hb yp
    have u := mul_nonneg ap (sq_nonneg y)
    refine ⟨by linarith, fun he => Or.inr ⟨?_,?_⟩⟩
    · have ceq : x*(1-t*x) = 0 := show c = 0 by linarith
      exact (sub_eq_zero.mp ((mul_eq_zero.mp ceq).resolve_left hx.ne')).symm
    · have yeq : a*y^2 = 0 := by linarith
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp yeq).resolve_left ha.ne')
  let k := (6-10*t+4*t^2)*x-x^2-(1-t)^2
  have hk : 0 < k := by
    have t1 : 0 < 2-7*t+4*t^2 := by nlinarith
    have ht : 0 < k+b := by
      have e : k+b = (2-7*t+4*t^2)*x+t*(1-t) := by unfold k b; ring
      rw [e]
      positivity
    linarith
  have sq : 4*a*p = (2*a*y+b)^2+(x-1)^2*k := by
    unfold p a b k
    ring
  have p1 := sq_nonneg (2*a*y+b)
  have p2 := mul_nonneg (sq_nonneg (x-1)) hk.le
  refine ⟨nonneg_of_mul_nonneg_right (by linarith only [sq,p1,p2] : 0 ≤ 4*a*p)
    (by positivity), fun he => Or.inl ?_⟩
  rw [he,mul_zero] at sq
  have xe : (x-1)^2*k = 0 := by linarith only [sq,p1,p2]
  have xi := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp xe).resolve_right hk.ne'))
  have ye : 2*a*y+b = 0 :=
    sq_eq_zero_iff.mp (by linarith only [sq,p1,p2])
  refine ⟨xi,?_⟩
  unfold a b at ye
  rw [xi] at ye
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp (show (y-1)*(1-t)=0 by linarith only [ye])).resolve_right hp.ne'

/-- The scaling r=D*s/(D-U+s) turns the averaged harmonic bound
into an inequality for the independent acceptance. -/
theorem calibrated (r D U s b : ℝ) (pos : 0 < D)
    (budget : 0 < D-U+s) (scale : r*(D-U+s) = s*D)
    (avg : (2*r*D-r^2)*s ≤ D^2*b+r^2*(D-U)) :
    s^2 ≤ b*(D-U+s) := by
  have h : s*D*r ≤ D^2*b := by
    linarith only [avg, congrArg (fun z => z*r) scale]
  have h' := mul_le_mul_of_nonneg_right h budget.le
  apply le_of_mul_le_mul_left _ (by positivity : 0 < D^2)
  linarith only [h', congrArg (fun z => z*(s*D)) scale]

/-- No room for the extra name. Each nonzero private projection has
rank r and its reduction has rank p, with outgoing dimension a. -/
theorem rankGap (a r p u : ℕ) (ha : 1 < a) (hr : 0 < r) (hu : 1 < u)
    (low : p ≤ a*r)
    (high : ((a^2-1)*u+1)*r ≤ a*p) : False := by
  have h : a^2 < (a^2-1)*u+1 := by
    have l : 0 < a^2-1 := by
      have z : 1 < a^2 := by nlinarith
      omega
    have e := Nat.mul_lt_mul_of_pos_left hu l
    rw [mul_one] at e
    omega
  have z := Nat.mul_lt_mul_of_pos_right h hr
  have t := Nat.mul_le_mul_left a low
  linarith

/-- Drop the eigenspace of the scaled Bob mean above four. Variables
x and y are square roots of the two scaled means. -/
theorem clip (x y : ℝ) (xp : 0 ≤ x) (yp : 0 ≤ y) :
    (if y ≤ 2 then y^2 else 6*x^2) ≤
      (x*y)^2+1-x^2+12*(x-1)^2+3*(x*y-1)^2 := by
  split
  next h =>
    have h1 : 0 ≤ 9-(1+y)^2 := by nlinarith
    linarith only [mul_nonneg h1 (sq_nonneg (x-1)),
      sq_nonneg ((1+y)*(x-1)+3*(x*y-1))]
  next h =>
    have q : 2*x ≤ x*y := by nlinarith
    have q' : (2*x)^2 ≤ (x*y)^2 := by gcongr
    linarith only [q',sq_nonneg (3*x*y-4),sq_nonneg (x-1)]

/-- Optimizing the elementary comparison made by rescaling the
matched test with t=2f/(1+f). The scalar h is its cross term. -/
theorem concentration (s d a h : ℝ) (ha : 0 ≤ a) (hs : s ≤ 1)
    (weak : s+a ≤ d+2*h) (charge : h^2 ≤ a*(1-s)) :
    a ≤ 2*(d+1-2*s)+2*(1-s) := by
  have key : 2*h ≤ a/2 + 2*(1-s) := by
    by_contra! he
    have h0 : 0 ≤ a/2 + 2*(1-s) := by linarith
    nlinarith only [sq_lt_sq' (by linarith : -(2*h) < a/2 + 2*(1-s)) he,
      sq_nonneg (a/2-2*(1-s)),charge]
  linarith

/-- Total deficit controls the local Bell fraction. -/
theorem stability (D s d a p y s' F : ℝ)
    (budget : 4 ≤ D) (hs : s ≤ 1)
    (left : a ≤ 2*(d+1-2*s)+2*(1-s))
    (right : 6*p+y ≤ d+12*a+3*(d+1-2*s))
    (kept : 1-s' ≤ 2*(1-s)+3*p) (bell : 2*s'-y ≤ F) :
    1-F ≤ 28*(D*(1-s)+d-1) := by
  nlinarith only [left,right,kept,bell,sub_nonneg.mpr hs,
    mul_nonneg (sub_nonneg.mpr budget) (sub_nonneg.mpr hs)]

end PairedNameThreshold
