import FiniteAffineProjectionFourier

/-! The public guard is live. The density relative to the uniform cube
    is two on every valid outcome and zero elsewhere. -/
namespace HiddenColorParityQueries

open ShortParity AffineProjection Classical

def density (a : Mask n) (d : Bool) (x : Mask n) : Int :=
  if dot a x = d then 2 else 0

theorem expanded (a : Mask n) (d : Bool) (x : Mask n) :
    density a d x = 1 + spin (dot a x) * spin d := by
  unfold density
  cases d <;> cases dot a x <;> decide

theorem volume (n : Nat) : cube (fun _ : Mask n => 1) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [cube, ih, Int.pow_succ]; omega

private theorem flat (a : Mask n) (ha : a ≠ emptyMask) :
    cube (fun x => spin (dot a x)) = 0 := by
  obtain ⟨h, _, hh⟩ := separation (rows := []) (a := a) ha
  have shift := cube_shift (fun x => spin (dot a x)) h
  simp only [dot_right, hh, spin_xor, cube_scale] at shift
  change cube (fun x => spin (dot a x)) * (-1) = _ at shift
  omega

theorem mean (a : Mask n) (ha : a ≠ emptyMask) (d : Bool) :
    cube (density a d) = 2^n := by
  rw [show density a d = _ from funext (expanded a d)]
  rw [cube_add, volume, cube_scale, flat a ha, Int.zero_mul, Int.add_zero]

theorem parityResponse (a b : Mask n) (hb : b ≠ emptyMask) (d : Bool) :
    walsh (density a d) b = if a=b then 2^n * spin d else 0 := by
  classical
  unfold walsh
  have aux (x : Mask n) : density a d x * spin (dot b x) =
      spin (dot b x) + spin (dot (sx a b) x) * spin d := by
    rw [expanded, Int.add_mul, Int.one_mul, dot_sx, spin_xor, Int.mul_right_comm]
  simp only [aux, cube_add, flat b hb, Int.zero_add, cube_scale]
  by_cases same : a=b
  · subst b
    simp only [sx_self, if_true, dot_empty, spin, Bool.false_eq_true, if_false]
    rw [volume]
  · rw [flat (sx a b) (fun h => same (eq_of_sx_empty h)), if_neg same, Int.zero_mul]

def jointMass (a b : Mask n) (d : Bool) : Nat → Int
  | 0 => 1
  | r+1 => cube (fun x => density a d x * density b d x * jointMass a b d r)

theorem pairSample (a b : Mask n) (ha : a ≠ emptyMask) (hb : b ≠ emptyMask)
    (d : Bool) (r : Nat) :
    jointMass a b d r = (2^n)^r * (if a=b then 2^r else 1) := by
  classical
  have single : cube (fun x => density a d x * density b d x) =
      2^n * (if a=b then 2 else 1) := by
    have aux (x : Mask n) : density a d x * density b d x =
        density a d x + density a d x * spin (dot b x) * spin d := by
      rw [expanded b, Int.mul_add, Int.mul_one, Int.mul_assoc]
    simp only [aux, cube_add, cube_scale, mean a ha]
    have h := parityResponse a b hb d
    unfold walsh at h
    rw [h]
    split <;> cases d <;> simp [spin] <;> omega
  induction r with
  | zero => simp [jointMass]
  | succ r ih =>
    rw [jointMass, cube_scale, single, ih, Int.pow_succ]
    by_cases h : a = b
    · rw [if_pos h, if_pos h, if_pos h, Int.pow_succ]
      ac_rfl
    · simp only [if_neg h, Int.mul_one]
      ac_rfl

#print axioms mean
#print axioms parityResponse
#print axioms pairSample

end HiddenColorParityQueries
