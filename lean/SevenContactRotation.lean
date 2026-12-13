import Mathlib.Tactic

/- Occupied to vacant odds. Independent copies at six children
   leave one incident contact for the parent or the marked edge. -/
namespace SevenContactRotation

noncomputable section

def f (x : ℝ) := (1 / (1+x)) ^ 6

theorem pos {x : ℝ} (h : 0 ≤ x) : 0 < f x := by
  unfold f
  positivity

theorem decreasing {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : f y ≤ f x := by
  apply pow_le_pow_left₀
  · have : 0 ≤ y := hx.trans h
    positivity
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

theorem brackets :
    255/1000 < f (255/1000) ∧ f (256/1000) < 256/1000 ∧
    258/1000 ≤ f (253/1000) ∧ f (258/1000) ≤ 253/1000 := by
  norm_num [f]

theorem expansion (x y : ℝ) (hx : 253/1000 ≤ x) (h : x ≤ y)
    (hy : y ≤ 258/1000) :
    6/5 * (y-x) ≤ f x - f y := by
  let u := 1/(1+x)
  let v := 1/(1+y)
  have xu : 0 < 1+x := by linarith
  have yv : 0 < 1+y := by linarith
  have hv : 0 ≤ v := by unfold v; positivity
  have hu : 0 ≤ u := by unfold u; positivity
  have vu : v ≤ u := one_div_le_one_div_of_le xu (by linarith)
  have low : 500/629 ≤ v := by unfold v; rw [le_div_iff₀ yv]; linarith
  have coeff : 6/5 ≤ 6 * v^5 * u * v := by
    calc
      6/5 ≤ 6 * (500/629 : ℝ)^5 * (500/629) * (500/629) := by norm_num
      _ ≤ _ := by
        gcongr
        exact low.trans vu
  have fact : u-v = (y-x)*u*v := by
    unfold u v
    field_simp
  change 6/5*(y-x) ≤ u^6-v^6
  calc
    _ ≤ (6*v^5*u*v)*(y-x) :=
      mul_le_mul_of_nonneg_right coeff (sub_nonneg.mpr h)
    _ = 6*v^5*(u-v) := by rw [fact]; ring
    _ ≤ _ := by
      rw [← sub_nonneg,
        show u^6-v^6-6*v^5*(u-v) =
          (u-v)^2*(u^4+2*u^3*v+3*u^2*v^2+4*u*v^3+5*v^4) by ring]
      positivity

private abbrev M : ℕ := 1000000
private def s (x : ℕ) : ℝ := x/(M:ℝ)

private theorem formula (i : ℕ) :
    f (s i) = (M:ℝ)^6 / ((M:ℝ)+i)^6 := by
  unfold f s
  have eq : 1 / (1 + i / (M:ℝ)) = (M:ℝ)/((M:ℝ)+i) := by
    have h : (0:ℝ)<M := by norm_num
    field_simp
  rw [eq,div_pow]

private def step (a b c d : ℕ) : Bool :=
  decide (M^7 ≤ c*(M+b)^6 ∧ d*(M+a)^6 ≤ M^7)

private theorem cross {a b c d : ℕ} (hp : step a b c d = true)
    {x y : ℝ} (hx : 0 ≤ x) (xl : x ≤ s a) (yh : s b ≤ y) :
    f y ≤ s c ∧ s d ≤ f x := by
  unfold step at hp
  obtain ⟨hc,hd⟩ := of_decide_eq_true hp
  have m : (0:ℝ)<M := by norm_num
  constructor
  · apply (decreasing (by unfold s; positivity) yh).trans
    rw [formula]
    unfold s
    rw [div_le_div_iff₀ (by positivity) m, ← pow_succ]
    exact_mod_cast hc
  · apply le_trans _ (decreasing hx xl)
    rw [formula]
    unfold s
    rw [div_le_div_iff₀ m (by positivity), ← pow_succ]
    exact_mod_cast hd

private abbrev Row := ℕ × ℕ × ℕ × ℕ

private def test (a b : ℕ) : List Row → Bool
  | [] => decide (32*a ≤ M ∧ 4*M ≤ 5*b)
  | (c,d,e,h)::rows => step a b c d && step c d e h && test e h rows

private theorem sound (rows : List Row) (a b : ℕ) (hp : test a b rows = true)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (xl : x ≤ s a) (yh : s b ≤ y) :
    f^[2*rows.length] x ≤ 1/32 ∧ 4/5 ≤ f^[2*rows.length] y := by
  induction rows generalizing a b x y with
  | nil =>
    simp only [test,decide_eq_true_eq] at hp
    simp only [List.length_nil, Nat.mul_zero, Function.iterate_zero_apply]
    have h1 : 32*(a:ℝ) ≤ M := by exact_mod_cast hp.1
    have h2 : 4*(M:ℝ) ≤ 5*b := by exact_mod_cast hp.2
    unfold s at xl yh
    constructor <;> norm_num [M] at * <;> linarith
  | cons row tail ih =>
    rcases row with ⟨c,d,e,h⟩
    simp only [test,Bool.and_eq_true] at hp
    have j := cross hp.1.1 hx xl yh
    have k := cross hp.1.2 (pos hy).le j.1 j.2
    rw [List.length_cons,Nat.mul_succ,Function.iterate_add_apply,Function.iterate_add_apply]
    exact ih e h hp.2 _ _ (pos (pos hx).le).le (pos (pos hy).le).le k.1 k.2

private def terminal : List Row := [
  (252300,258400,251819,259268),
  (250779,259866,250066,261165),
  (248525,262060,247469,264007),
  (245191,265351,243632,268277),
  (240279,270301,237991,274715),
  (233089,277776,229759,284468),
  (222670,289121,217891,299326),
  (207822,306442,201122,322093),
  (187253,333025,178226,357059),
  (160107,373790,148758,410215),
  (127142,435139,114456,487672),
  (92248,521942,80466,588941),
  (62138,628540,53606,696489),
  (41947,731022,37170,781495),
  (31282,803341,29076,831257)]

theorem certificate : test 253000 258000 terminal = true := by decide

theorem thirty (x y : ℝ) (hx : 0 ≤ x) (xl : x ≤ 253/1000)
    (yh : 258/1000 ≤ y) :
    f^[30] x ≤ 1/32 ∧ 4/5 ≤ f^[30] y := by
  have xl' : x ≤ s 253000 := by norm_num [s,M]; linarith
  have yh' : s 258000 ≤ y := by norm_num [s,M]; linarith
  exact sound terminal 253000 258000 certificate x y hx (by linarith) xl' yh'

theorem marker (r heat measured : ℝ) (hr : 0 ≤ r)
    (warm : |heat-1/(1+2*r)| ≤ 1/1024)
    (noisy : |measured-heat| ≤ 1/4) :
    (r ≤ 1/32 → 2/3+1/48 ≤ measured) ∧
    (4/5 ≤ r → measured ≤ 2/3-1/48) := by
  rcases abs_le.mp warm with ⟨a,b⟩
  rcases abs_le.mp noisy with ⟨c,d⟩
  constructor
  · intro h
    have raw : 16/17 ≤ 1/(1+2*r) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith
  · intro h
    have raw : 1/(1+2*r) ≤ 5/13 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith

end
end SevenContactRotation

#print axioms SevenContactRotation.brackets
#print axioms SevenContactRotation.expansion
#print axioms SevenContactRotation.certificate
#print axioms SevenContactRotation.thirty
#print axioms SevenContactRotation.marker
