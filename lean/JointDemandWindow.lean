/- The inequalities use raw totals after subtracting all rigid offsets.
   The four tests for the same pair are simultaneous. -/
namespace JointDemandWindow

theorem joint (u v : Int) (h : u%15 = 0) (g : (v-11)%15 = 0)
    (_hu : 0 ≤ u ∧ u ≤ 15) (hv : -8 ≤ v ∧ v ≤ 15)
    (minus : -8 ≤ u-v ∧ u-v ≤ 16)
    (plus : 0 ≤ u+v ∧ u+v ≤ 22) : False := by
  omega

theorem rectangle (a b c n : Int) (_hn : 0 < n)
    (ha : 0 ≤ a ∧ a ≤ 7*n) (hb : 0 ≤ b ∧ b ≤ 8*n)
    (hc : 0 ≤ c ∧ c ≤ 8*n) :
    let u := a+b
    let v := a-b+c
    (0 ≤ u ∧ u ≤ 15*n) ∧ (-8*n ≤ v ∧ v ≤ 15*n) ∧
    (-8*n ≤ u-v ∧ u-v ≤ 16*n) ∧ (0 ≤ u+v ∧ u+v ≤ 22*n) := by
  dsimp
  omega

theorem differenceParity (a b : Int) :
     let roundUp := fun z : Int => z + 15*(z%2)
     ((roundUp a)-(roundUp b))-(a-b)=0 ∨
     ((roundUp a)-(roundUp b))-(a-b)=15 ∨
     ((roundUp a)-(roundUp b))-(a-b)= -15 := by
  dsimp
  omega

-- D/15 ≤ 1+2/sqrt(3) implies D≤32. The second row can be
-- supported on the frozen positions plus at most 14 others.
theorem supports (D e f g : Int) (h : 3*((D-15)*(D-15)) ≤ 900 ∨ D ≤ 15)
    (he : e ≤ D) (hf : f ≤ 2*e) (hg : g < 15) :
    e ≤ 32 ∧ f+g ≤ 78 := by
  have hD : D ≤ 32 := by
    by_cases c : 33 ≤ D
    · have p : 18 * 18 ≤ (D-15)*(D-15) :=
        Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      omega
    · omega
  omega

#print axioms joint
#print axioms rectangle
#print axioms differenceParity
#print axioms supports
end JointDemandWindow
