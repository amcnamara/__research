import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Abel

/-! A local square estimate for a pair of opposite exchange blocks. -/
namespace SoftExchangeBlock
open Matrix Finset
open scoped ComplexOrder

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma scale {A : Matrix α α ℂ} (h : A.PosSemidef)
    {b : ℝ} (hb : 0 ≤ b) : (b • A).PosSemidef := by
  have e := h.mul_mul_conjTranspose_same (Real.sqrt b • (1 : Matrix α α ℂ))
  simpa only [conjTranspose_smul, star_trivial, conjTranspose_one, smul_mul,
    Matrix.mul_smul, one_mul, mul_one, smul_smul, Real.mul_self_sqrt hb] using e


theorem sandwich {R G H : Matrix α α ℂ} {t : ℝ}
    (ht : 0 ≤ t) (eg : R * Rᴴ = G) (hh : Hᴴ = H)
    (h : (H-G).PosSemidef) (r : ((1 : Matrix α α ℂ)-G).PosSemidef)
    (s : ((1 : Matrix α α ℂ)-Rᴴ*R).PosSemidef) :
    ((1+t) • (H*(t • (1 : Matrix α α ℂ)+H)) -
     (t • (1 : Matrix α α ℂ)+H)*G*(t • (1 : Matrix α α ℂ)+H)).PosSemidef := by
  have a := r.mul_mul_conjTranspose_same H
  rw [hh] at a
  have b : ((H-G)*(H-G)).PosSemidef := by
    simpa only [pow_two] using h.pow 2
  have c := s.mul_mul_conjTranspose_same R
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, ← Matrix.mul_assoc,
      eg, Matrix.mul_assoc, eg] at c
  have bound := a.add ((scale ((b.add h).add c) ht).add (scale (scale h ht) ht))
  suffices (1+t) • (H*(t • (1 : Matrix α α ℂ)+H)) -
      (t • (1 : Matrix α α ℂ)+H)*G*(t • (1 : Matrix α α ℂ)+H) =
      H*(1-G)*H + (t • ((H-G)*(H-G)+(H-G)+(G-G*G)) + t • t • (H-G)) by
    rw [this]
    exact bound
  simp only [add_smul, one_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_sub, smul_add, Matrix.mul_assoc]
  abel

theorem localBlock {R G H J : Matrix α α ℂ} {t : ℝ}
    (ht : 0 ≤ t) (eg : R * Rᴴ = G) (hh : Hᴴ = H)
    (h : (H-G).PosSemidef) (r : ((1 : Matrix α α ℂ)-G).PosSemidef)
    (s : ((1 : Matrix α α ℂ)-Rᴴ*R).PosSemidef)
    (hj : Jᴴ = J)
    (jl : J*(t • (1 : Matrix α α ℂ)+H)=1)
    (jr : (t • (1 : Matrix α α ℂ)+H)*J=1) :
    ((1+t) • (J*H)-G).PosSemidef := by
  have c := (sandwich ht eg hh h r s).mul_mul_conjTranspose_same J
  rw [hj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc J (H*_), Matrix.mul_assoc H, jr, Matrix.mul_one,
      ← Matrix.mul_assoc J, ← Matrix.mul_assoc J, jl, Matrix.one_mul,
      Matrix.mul_assoc, jr, Matrix.mul_one] at c
  exact c

end SoftExchangeBlock
#print axioms SoftExchangeBlock.sandwich
#print axioms SoftExchangeBlock.localBlock
