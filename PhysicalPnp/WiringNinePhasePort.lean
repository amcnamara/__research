import PhysicalPnp.WiringNinePhase
import PhysicalPnp.WiringBundledMinor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! An explicit nine-position diagnostic for the two raw wirings. Its
negative residue is independent of the trial assignment. On the positive
input the fixed Boolean lane assignment gives residue zero. -/
namespace PhysicalPnp.WiringNinePhase

open SharingCircle (rot Order)
open WiringCrossingDefect (lane side cells down twist port)

def program (j : ℕ) (b : Bool) : Order (cells j*6) := wires (down j) (fun c => twist c.val) b
def file (j : ℕ) (b : Bool) := SharingCircle.word (rot _) (program j b)

theorem file_iff (j : ℕ) (b : Bool) : HistoryCNF.BinarySAT (file j b) ↔ b=true :=
  raw _ _ (by have := WiringCrossingDefect.count_residue j; omega) b

theorem same_length (j : ℕ) : (file j true).length=(file j false).length := SharingCircle.same_length ..

theorem raw_square (j : ℕ) (b : Bool) : ∃ F, HistoryCNF.parse (file j b)=some F ∧
    Nonempty (WiringIncidence.Rectangle F (side j) (side j)) := by
  refine ⟨_,WiringIncidence.parsed _ _,⟨?_⟩⟩
  apply WiringIncidence.groupedRectangle (l:=5) (show side j*side j=cells j from rfl)
  intro r s c near
  let a := WiringIncidence.rowMajor (show side j*side j=cells j from rfl) (r,c)
  refine ⟨table b (twist a.val) 0,?_⟩
  change wires (down j) _ b (port a 0) = port _ _
  rw [wire_at]
  exact congrArg (fun z => port z _) (WiringIncidence.south rfl r s c near)

def mismatch (p : Order (m*6)) (x : Fin (m*6) → ZMod 9) : ZMod 9 :=
  ∑ i, weight (lane i)*(1-(x i+x (rot _ i)+x (p i)))

theorem negative_residue (down_ : Order m) (mask : Fin m → Bool) (x : Fin (m*6) → ZMod 9) :
    mismatch (wires down_ mask false) x=3*(m:ZMod 9) := by
  simp only [mismatch,mul_sub,mul_one,Finset.sum_sub_distrib,sum_left,sum_weights,sub_zero]

theorem positive_residue (down_ : Order m) (mask : Fin m → Bool) :
    mismatch (wires down_ mask true) (fun i => ((selected (lane i)).toNat : ZMod 9))=0 := by
  have ok := positive down_ mask
  unfold mismatch
  apply Finset.sum_eq_zero
  intro i _
  have row : ((selected (lane i)).toNat : ZMod 9)+(selected (lane (rot _ i))).toNat+
      (selected (lane (wires down_ mask true i))).toNat=1 := by
    simpa only [Function.comp_apply,Nat.cast_add,Nat.cast_one] using congrArg (fun v : ℕ => (v:ZMod 9)) (ok i)
  simp only [row,sub_self,mul_zero]

def diagnostic (j : ℕ) (b : Bool) : ZMod 9 :=
  mismatch (program j b) (fun i => ((selected (lane i)).toNat : ZMod 9))

theorem response (j : ℕ) (b : Bool) : diagnostic j b = if b then 0 else 3 := by
  cases b with
  | true => exact positive_residue _ _
  | false =>
    rw [diagnostic,program,negative_residue]
    have div := Nat.mod_add_div (cells j) 3
    rw [WiringCrossingDefect.count_residue] at div
    have count : 3*cells j=9*(cells j/3)+3 := by omega
    change 3*(cells j:ZMod 9)=3
    rw [show (3:ZMod 9)*(cells j:ZMod 9)=((3*cells j:ℕ):ZMod 9) by push_cast; rfl,count]
    push_cast
    simp [show (9 : ZMod 9)=0 by decide]

noncomputable def angle (r : ZMod 9) : ℝ := 2*Real.pi*(r.val:ℝ)/9

theorem amplitude (j : ℕ) (b : Bool) : Real.cos (angle (diagnostic j b))=if b then 1 else -1/2 := by
  rw [response]
  cases b with
  | true => simp [angle]
  | false =>
    change Real.cos (2*Real.pi*((3:ZMod 9).val:ℝ)/9) = -1/2
    rw [show (3:ZMod 9).val=3 by rfl,show 2*Real.pi*((3:ℕ):ℝ)/9=2*(Real.pi/3) by push_cast; ring,
      Real.cos_two_mul,Real.cos_pi_div_three]
    norm_num

private theorem cosine_error (a b : ℝ) : |Real.cos a-Real.cos b| ≤ |a-b| := by
  calc |Real.cos a-Real.cos b| = 2 * |Real.sin ((a+b)/2)| * |Real.sin ((a-b)/2)| := by
         rw [Real.cos_sub_cos,abs_mul,abs_mul]; norm_num
       _ ≤ 2 * 1 * |(a-b)/2| := by
         exact mul_le_mul (mul_le_mul_of_nonneg_left
           (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩) (by norm_num))
           Real.abs_sin_le_abs (abs_nonneg _) (by norm_num)
       _ = _ := by rw [abs_div]; norm_num; ring

/-- An angular error in radians and a further amplitude error still leave
a fixed gap between the two physically observable outputs. -/
theorem sensor (j : ℕ) (b : Bool) (θ reading : ℝ) (angular : |θ-angle (diagnostic j b)| ≤ 1/8)
    (noise : |reading-Real.cos θ| ≤ 1/4) :
    (HistoryCNF.BinarySAT (file j b) → 5/8 ≤ reading) ∧
    (¬ HistoryCNF.BinarySAT (file j b) → reading ≤ -1/8) := by
  have drift := (cosine_error θ (angle (diagnostic j b))).trans angular
  rw [amplitude] at drift
  rw [file_iff]
  rcases abs_le.mp drift with ⟨lo,hi⟩
  rcases abs_le.mp noise with ⟨nlo,nhi⟩
  cases b <;> simp_all <;> linarith

end PhysicalPnp.WiringNinePhase
