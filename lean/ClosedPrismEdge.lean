import Mathlib.Tactic

/-! Back substitution at a seven-vertex cell. The hypotheses d ≤ b,c
follow by erasure at the ends of the deleted edge. -/
namespace ClosedPrismEdge

def free (a b c d : ℝ) := 11*a + 8*b + 8*c + 6*d
def taken (a b c d : ℝ) := 7*a + 5*b + 5*c + 4*d

theorem substitute (a b c d : ℝ) :
    2*free a b c d - 3*taken a b c d = a+b+c := by
  unfold free taken
  ring

theorem range {a b c d : ℝ} (ha : 0 < a) (hd : 0 ≤ d)
    (left : d ≤ b) (right : d ≤ c) :
    5/8 ≤ taken a b c d / free a b c d ∧
    taken a b c d / free a b c d ≤ 7/11 := by
  have hb := hd.trans left
  have hc := hd.trans right
  unfold free taken
  have pos : 0 < 11*a + 8*b + 8*c + 6*d := by positivity
  constructor
  · rw [le_div_iff₀ pos]
    linarith only [ha, hd]
  · rw [div_le_iff₀ pos]
    linarith only [left, right]

open Real

private theorem bound {x y : ℝ} (hy : 0 < y) (le : y ≤ x) (cap : x ≤ 7/11) :
    log (2-3*y) - log (2-3*x) ≤ 21 * (log x - log y) := by
  have hx := hy.trans_le le
  have a : 0 < 2 - 3*x := by linarith
  have b : 0 < 2 - 3*y := by linarith
  have first := log_le_sub_one_of_pos (div_pos b a)
  have second := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div b.ne' a.ne'] at first
  rw [log_div hy.ne' hx.ne'] at second
  have h : (2-3*y)/(2-3*x) - 1 ≤ 21 * (1 - y/x) := by
    field_simp
    rw [div_le_div_iff₀ a hx]
    nlinarith only [mul_nonneg (sub_nonneg.mpr le) (show 0 ≤ 42-66*x by linarith)]
  linarith only [first,second,h]

theorem stable {x y : ℝ} (hx : 5/8 ≤ x) (hy : 5/8 ≤ y)
    (cx : x ≤ 7/11) (cy : y ≤ 7/11) :
    |log (2-3*y) - log (2-3*x)| ≤ 21 * |log x - log y| := by
  have px : 0 < x := by linarith
  have py : 0 < y := by linarith
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log (show 0 < 2-3*x by linarith)
        (show 2-3*x ≤ 2-3*y by linarith))),
        abs_of_nonneg (sub_nonneg.mpr (log_le_log py h))]
    exact bound py h cx
  · rw [abs_sub_comm (log (2-3*y)), abs_sub_comm (log x),
        abs_of_nonneg (sub_nonneg.mpr (log_le_log (show 0 < 2-3*y by linarith)
        (show 2-3*y ≤ 2-3*x by linarith))),
        abs_of_nonneg (sub_nonneg.mpr (log_le_log px h))]
    exact bound px h cy

#print axioms substitute
#print axioms range
#print axioms stable

end ClosedPrismEdge
