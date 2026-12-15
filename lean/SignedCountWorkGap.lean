import Mathlib

/-! A rank obstruction on the three central conflict counts of a single
signed source. The two plane coordinates are normalized against axis one.
The triangle comparison is expressed without divisions. -/
namespace SignedCountWorkGap

def det3 (x y z : ℝ) := 1 + 2*x*y*z - x^2 - y^2 - z^2

theorem planar (x a y b : ℝ) (ha : x^2+a^2=1) (hb : y^2+b^2=1) :
    det3 x y (x*y+a*b) = 0 := by
  unfold det3
  linear_combination (y^2-1)*ha - a^2*hb

theorem interior : det3 (-1/2) (-1/10) (-11/16) = 1271/6400 := by
  norm_num [det3]

theorem triangle (t r m d delta : ℝ)
    (ht : 0 ≤ t) (hr : t ≤ r) (hm : 0 < m)
    (eq : t^2 - m^2 = 2*m*d*delta) :
    2*m*d^2*delta^2 ≤ (r+m)^2*(d*delta - (t-m)) := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*m by positivity)
  calc
    _ = (2*m*d*delta)^2 := by ring
    _ = (t-m)^2*(t+m)^2 := by rw [←eq]; ring
    _ ≤ (t-m)^2*(r+m)^2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ = _ := by linear_combination (r+m)^2 * eq

theorem planarDeficit (x y z : ℝ) (h : det3 x y z = 0) :
    1/1800 ≤ (2/9)*(x+1/2)^2 + (10/121)*(y+1/10)^2 + (64/81)*(z+11/16)^2 := by
  by_contra! bad
  have hx : (x+1/2)^2 ≤ (1/20:ℝ)^2 := by
    nlinarith [sq_nonneg (y+1/10), sq_nonneg (z+11/16)]
  have hy : (y+1/10)^2 ≤ (1/12:ℝ)^2 := by
    nlinarith [sq_nonneg (x+1/2), sq_nonneg (z+11/16)]
  have hz : (z+11/16)^2 ≤ (1/36:ℝ)^2 := by
    nlinarith [sq_nonneg (x+1/2), sq_nonneg (y+1/10)]
  have ax : |x| ≤ 11/20 := by rw [abs_le]; constructor <;> nlinarith
  have ay : |y| ≤ 11/60 := by rw [abs_le]; constructor <;> nlinarith
  have az : |z| ≤ 103/144 := by rw [abs_le]; constructor <;> nlinarith
  have a : |x*y*z| ≤ 11/20 * (11/60) * (103/144) := by
    rw [abs_mul, abs_mul]
    gcongr
  have hb := (abs_le.mp a).1
  have x2 := sq_le_sq' (abs_le.mp ax).1 (abs_le.mp ax).2
  have y2 := sq_le_sq' (abs_le.mp ay).1 (abs_le.mp ay).2
  have z2 := sq_le_sq' (abs_le.mp az).1 (abs_le.mp az).2
  unfold det3 at h
  linarith only [hb,x2,y2,z2,h]

theorem scalarBound (x y z s : ℝ) (h : det3 x y z = 0)
    (loss : (2/9)*(x+1/2)^2 + (10/121)*(y+1/10)^2 + (64/81)*(z+11/16)^2
        ≤ 128*(777/2560 - s)) :
    s ≤ 777/2560 - 1/230400 := by
  linarith [planarDeficit x y z h]

#print axioms planar
#print axioms interior
#print axioms triangle
#print axioms planarDeficit
#print axioms scalarBound
end SignedCountWorkGap
