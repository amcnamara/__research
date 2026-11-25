import PhysicalPnp.FoldedSATEvaluator

/-! Fixed-point orbit arithmetic. All fold numerators use denominator
`d`. All decoded coordinates use denominator `2*d`, independent of
the number of gate iterations. -/

namespace PhysicalPnp.FoldedSAT.Evaluator.Fixed

open RobustWitness (Meter)
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def ratio (d a : ℤ) : K := (a : K)/(d : K)

def next (d a : ℤ) := min d (min (4*a) (4*(d-a)))
def digit (d a : ℤ) := max 0 (min (2*d) (4*a-d))

def stage (d a : ℤ) : Meter (ℤ×ℤ) := ⟨(digit d a,next d a),10⟩
def coordinates (d a : ℤ) (n : ℕ) := scan (stage d) n a n

private theorem monotone {d : ℤ} (hd : 0<d) : Monotone (ratio (K:=K) d) := by
  intro a b ab
  exact div_le_div_of_nonneg_right (by exact_mod_cast ab) (by exact_mod_cast hd.le)

theorem ratio_max {d : ℤ} (hd : 0<d) (a b : ℤ) :
    ratio d (max a b) = max (ratio d a : K) (ratio d b) := (monotone hd).map_max

theorem ratio_min {d : ℤ} (hd : 0<d) (a b : ℤ) :
    ratio d (min a b) = min (ratio d a : K) (ratio d b) := (monotone hd).map_min

theorem ratio_unit {d : ℤ} (hd : 0<d) : ratio d d=(1:K) := by
  unfold ratio
  exact div_self (by exact_mod_cast hd.ne')

theorem ratio_complement {d : ℤ} (hd : 0<d) (a : ℤ) :
    ratio d (d-a) = 1-(ratio d a : K) := by
  simp only [ratio,Int.cast_sub,sub_div]
  rw [div_self (by exact_mod_cast hd.ne')]

theorem ratio_next {d : ℤ} (hd : 0<d) (a : ℤ) :
    ratio d (next d a)=fold (ratio d a : K) := by
  simp only [next,ratio_min hd,ratio_unit hd,fold]
  have scale (z : ℤ) : ratio d (4*z)=(4:K)*ratio d z := by
    unfold ratio; push_cast; ring
  rw [scale,scale,ratio_complement hd]

theorem ratio_digit {d : ℤ} (hd : 0<d) (a : ℤ) :
    ratio (2*d) (digit d a)=select (ratio d a : K) := by
  have twice : 0<2*d := by omega
  simp only [digit,ratio_max twice,ratio_min twice,ratio_unit twice,select]
  have zero : ratio (2*d) 0=(0:K) := by simp [ratio]
  have last : ratio (2*d) (4*a-d)=2*(ratio d a : K)-1/2 := by
    unfold ratio
    push_cast
    have nonzero : (d:K)≠0:=by exact_mod_cast hd.ne'
    field_simp
    ring
  rw [zero,last]

theorem orbit {d : ℤ} (hd : 0<d) (a : ℤ) (n : ℕ) :
    ratio d ((next d)^[n] a)=fold^[n] (ratio d a : K) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ratio_next hd,ih]

theorem tip {d : ℤ} (hd : 0<d) (a : ℤ) (n : ℕ) :
    ratio d (coordinates d a n).tip=fold^[n] (ratio d a : K) := by
  have h : (coordinates d a n).tip=(next d)^[n] a:=scan_tip ..
  rw [h,orbit hd]

theorem cells {d : ℤ} (hd : 0<d) (a : ℤ) (n : ℕ) (i : Fin n) :
    ratio (2*d) ((coordinates d a n).cells.get i)=values n (ratio d a : K) i := by
  have h : (coordinates d a n).cells.get i=digit d ((next d)^[i.val] a):=scan_cell ..
  rw [h,ratio_digit hd,orbit hd]
  rfl

theorem next_range {d a : ℤ} (lo : 0≤a) (hi : a≤d) : 0≤next d a ∧ next d a≤d := by
  exact ⟨le_min (lo.trans hi) (le_min (by omega) (by omega)),min_le_left ..⟩

theorem digit_range {d : ℤ} (hd : 0≤d) (a : ℤ) : 0≤digit d a ∧ digit d a≤2*d :=
  ⟨le_max_left ..,max_le (by omega) (min_le_left ..)⟩

theorem tip_range {d a : ℤ} (lo : 0≤a) (hi : a≤d) (n : ℕ) :
    0≤(coordinates d a n).tip ∧ (coordinates d a n).tip≤d := by
  have h : (coordinates d a n).tip=(next d)^[n] a:=scan_tip ..
  rw [h]
  clear h
  induction n with
  | zero => exact ⟨lo,hi⟩
  | succ n ih => rw [Function.iterate_succ_apply']; exact next_range ih.1 ih.2

theorem cell_range {d : ℤ} (hd : 0≤d) (a : ℤ) (n : ℕ) (i : Fin n) :
    0≤(coordinates d a n).cells.get i ∧ (coordinates d a n).cells.get i≤2*d := by
  have h : (coordinates d a n).cells.get i=digit d ((next d)^[i.val] a):=scan_cell ..
  rw [h]
  exact digit_range hd _

theorem coordinate_work (d a : ℤ) (n : ℕ) : (coordinates d a n).work=13*n+2 := by
  have cost:=scan_work (stage d) n a n 10 (fun _=>rfl)
  change (scan (stage d) n a n).work=_
  omega

end PhysicalPnp.FoldedSAT.Evaluator.Fixed
