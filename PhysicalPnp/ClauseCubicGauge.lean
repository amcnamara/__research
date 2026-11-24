import PhysicalPnp.ClauseCubicGaugeCoefficients

/-! Exact extrema of the face curvatures, with assignments attaining the
bounds. A sign frame is valid precisely when all the resulting pair bounds
are nonpositive. -/

namespace PhysicalPnp.ClauseCubicGauge

open CubicEncoding (sign)
open ClauseWalsh (Terms evaluate)

/-- The independent maximizing or minimizing signs of the remaining sites. -/
def extremizer (ts : Terms n) (i j : Fin n) (upper : Bool) (k : Fin n) : Bool :=
  if upper then decide (triple ts i j k < 0) else decide (0 < triple ts i j k)

private theorem sign_max (a : ℤ) : a*sign (decide (a<0))=|a| := by
  by_cases neg : a<0
  · simp [sign,neg,abs_of_neg neg]
  · simp [sign,neg,abs_of_nonneg (le_of_not_gt neg)]

private theorem sign_min (a : ℤ) : a*sign (decide (0<a))= -|a| := by
  by_cases pos : 0<a
  · simp [sign,pos,abs_of_pos pos]
  · simp [sign,pos,abs_of_nonpos (le_of_not_gt pos)]

theorem face_upper (ts : Terms n) (i j : Fin n) :
    affineFace ts i j (extremizer ts i j true)=pair ts i j + radius ts i j := by
  simp only [affineFace,radius,extremizer,if_true,sign_max]

theorem face_lower (ts : Terms n) (i j : Fin n) :
    affineFace ts i j (extremizer ts i j false)=pair ts i j - radius ts i j := by
  simp [affineFace,radius,extremizer,sign_min,sub_eq_add_neg]

theorem face_bounds (ts : Terms n) (i j : Fin n) (x : Bits n) :
    pair ts i j - radius ts i j ≤ affineFace ts i j x ∧
      affineFace ts i j x ≤ pair ts i j + radius ts i j := by
  have bound (k : Fin n) : -|triple ts i j k| ≤ triple ts i j k*sign (x k) ∧
      triple ts i j k*sign (x k) ≤ |triple ts i j k| := by
    cases x k <;> simp only [sign,Bool.false_eq_true,if_false,if_true,mul_one,mul_neg,neg_le_neg_iff]
    · exact ⟨neg_abs_le _,le_abs_self _⟩
    · exact ⟨le_abs_self _,neg_le_abs _⟩
  constructor
  · simp only [affineFace,radius,sub_eq_add_neg,add_le_add_iff_left,←Finset.sum_neg_distrib]
    exact Finset.sum_le_sum (fun k _=>(bound k).1)
  · exact add_le_add_left (Finset.sum_le_sum (fun k _=>(bound k).2)) _

/-- One quarter of the largest switched curvature on this pair. -/
def ceiling (ts : Terms n) (i j : Fin n) (a b : Bool) : ℤ :=
  sign a*sign b*pair ts i j + radius ts i j

def worstFace (ts : Terms n) (g : Bits n) (i j : Fin n) : Bits n :=
  switch g (extremizer ts i j (g i == g j))

theorem curvature_attains (ts : Terms n) (small : Cubic ts) (g : Bits n) (i j : Fin n)
    (ne : i≠j) :
    curvature (fun y=>evaluate (switch g y) ts) i j (worstFace ts g i j) =
      4*ceiling ts i j (g i) (g j) := by
  rw [curvature_switch (fun y=>evaluate y ts) g,curvature_eq ts small i j ne,worstFace,switch_twice]
  cases g i <;> cases g j <;> simp [ceiling,sign,face_upper,face_lower] <;> ring

theorem curvature_le (ts : Terms n) (small : Cubic ts) (g : Bits n) (i j : Fin n)
    (ne : i≠j) (x : Bits n) :
    curvature (fun y=>evaluate (switch g y) ts) i j x ≤ 4*ceiling ts i j (g i) (g j) := by
  have bounds := face_bounds ts i j (switch g x)
  rw [curvature_switch (fun y=>evaluate y ts) g,curvature_eq ts small i j ne]
  cases g i <;> cases g j <;> simp [ceiling,sign] <;> omega

theorem submodular_iff (ts : Terms n) (small : Cubic ts) (g : Bits n) :
    Submodular (fun x=>evaluate (switch g x) ts) ↔
      ∀ i j, i≠j → ceiling ts i j (g i) (g j)≤0 := by
  constructor
  · intro h i j ne
    have test := h i j ne (worstFace ts g i j)
    rw [curvature_attains ts small g i j ne] at test
    omega
  · intro h i j ne x
    have upper := curvature_le ts small g i j ne x
    have := h i j ne
    omega

/-- If one face can take both strict signs over its environments, no coordinate
complementation can make the entire energy submodular. -/
theorem no_gauge_of_large_radius (ts : Terms n) (small : Cubic ts) (i j : Fin n)
    (ne : i≠j) (large : |pair ts i j| < radius ts i j) :
    ¬∃g,Submodular (fun x=>evaluate (switch g x) ts) := by
  rintro ⟨g,h⟩
  have bad := (submodular_iff ts small g).mp h i j ne
  have both := abs_lt.mp large
  cases hi : g i <;> cases hj : g j <;> simp [ceiling,hi,hj,sign] at bad <;> omega

end PhysicalPnp.ClauseCubicGauge
