import PhysicalPnp.SplitCubicTrace
import Mathlib.AlgebraicGeometry.EllipticCurve.Group
import Mathlib.GroupTheory.Coset.Card

/-! The rational two-torsion of a split separable cubic, using the group
law on mathlib's nonsingular Weierstrass points. -/
namespace PhysicalPnp.SplitCubicTrace

open WeierstrassCurve

variable {K : Type*} [Field K]

def curve (a b c : K) : WeierstrassCurve K :=
  ⟨0,-(a+b+c),0,a*b+a*c+b*c,-(a*b*c)⟩

theorem discriminant (a b c : K) :
    (curve a b c).Δ = 2^4*(a-b)^2*(a-c)^2*(b-c)^2 := by
  simp only [curve,Δ,b₂,b₄,b₆,b₈]
  ring

theorem smooth {a b c : K} (odd : ringChar K ≠ 2) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    (curve a b c).Δ≠0 := by
  rw [discriminant]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Ring.two_ne_zero odd))
    (pow_ne_zero _ (sub_ne_zero.mpr ab))) (pow_ne_zero _ (sub_ne_zero.mpr ac)))
    (pow_ne_zero _ (sub_ne_zero.mpr bc))

theorem equation (a b c x y : K) :
    (curve a b c).toAffine.Equation x y ↔ y^2=cubic a b c x := by
  rw [Affine.equation_iff]
  simp only [curve,WeierstrassCurve.toAffine,zero_mul,add_zero,cubic]
  ring_nf

theorem on_curve {a b c : K} (good : (curve a b c).Δ≠0) (x y : K) :
    (curve a b c).toAffine.Nonsingular x y ↔ y^2=cubic a b c x :=
  ((curve a b c).toAffine.equation_iff_nonsingular_of_Δ_ne_zero good).symm.trans (equation a b c x y)

def coordinates {a b c : K} (good : (curve a b c).Δ≠0) :
    (curve a b c).toAffine.Point ≃ Option (Σ x : K,{y : K // y^2=cubic a b c x}) where
  toFun
    | .zero => none
    | .some (x:=x) (y:=y) h => some ⟨x,y,(on_curve good x y).mp h⟩
  invFun
    | none => .zero
    | some ⟨x,y,h⟩ => .some ((on_curve good x y).mpr h)
  left_inv p := by cases p <;> rfl
  right_inv p := by rcases p with _|⟨x,y,h⟩ <;> rfl

theorem card_points [Fintype K] [DecidableEq K] {a b c : K} (good : (curve a b c).Δ≠0) :
    Nat.card (curve a b c).toAffine.Point = points (cubic a b c) := by
  rw [Nat.card_congr (coordinates good),Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_sigma]
  simp only [Fintype.card_subtype,points,add_comm 1]

def twoTorsion (G : Type*) [AddCommGroup G] : AddSubgroup G where
  carrier := {p : G | -p=p}
  zero_mem' := neg_zero
  add_mem' {p q} hp hq := by change -(p+q)=p+q; rw [neg_add,hp,hq]
  neg_mem' {_} hp := congrArg Neg.neg hp

private theorem root_iff (a b c x : K) : (0:K)=cubic a b c x ↔ x=a ∨ x=b ∨ x=c := by
  rw [eq_comm]; simp [cubic,sub_eq_zero,or_assoc]

private theorem y_zero {a b c x y : K} (odd : ringChar K≠2)
    (h : (curve a b c).toAffine.Nonsingular x y)
    (fixed : -(Affine.Point.some h) = Affine.Point.some h) : y=0 := by
  have yy : -y=y := by
    simpa only [Affine.Point.neg_some,Affine.Point.some.injEq,true_and,curve,Affine.negY,zero_mul,sub_zero]
      using fixed
  apply (mul_eq_zero.mp (show (2:K)*y=0 by linear_combination -1*yy)).resolve_left (Ring.two_ne_zero odd)

private def roots [DecidableEq K] (a b c : K) : Finset K := {a,b,c}

omit [Field K] in
private theorem mem_roots [DecidableEq K] (a b c x : K) : x∈roots a b c ↔ x=a ∨ x=b ∨ x=c := by
  simp [roots]

private def rootPoint [DecidableEq K] {a b c : K} (good : (curve a b c).Δ≠0)
    (x : roots a b c) : twoTorsion (curve a b c).toAffine.Point := by
  let h : (curve a b c).toAffine.Nonsingular x 0 := (on_curve good _ _).mpr
    (by simpa only [zero_pow (by decide : 2 ≠ 0)] using (root_iff a b c x).mpr ((mem_roots ..).mp x.property))
  refine ⟨Affine.Point.some h,?_⟩
  change -(Affine.Point.some h) = Affine.Point.some h
  simp [Affine.Point.neg_some,Affine.Point.some.injEq,curve]

private noncomputable def rootTable [DecidableEq K] {a b c : K} (good : (curve a b c).Δ≠0) :
    Option ↥(roots a b c) → twoTorsion (curve a b c).toAffine.Point
  | none => 0
  | some x => rootPoint good x

private theorem rootTable_injective [DecidableEq K] {a b c : K} (good : (curve a b c).Δ≠0) :
    Function.Injective (rootTable good) := by
  rintro (_ | i) (_ | j) h
  · rfl
  · exact (Affine.Point.some_ne_zero _ (congrArg Subtype.val h).symm).elim
  · exact (Affine.Point.some_ne_zero _ (congrArg Subtype.val h)).elim
  · apply congrArg some
    apply Subtype.ext
    exact ((Affine.Point.some.injEq ..).mp (congrArg Subtype.val h)).1

private theorem rootTable_surjective [DecidableEq K] {a b c : K} (odd : ringChar K≠2)
    (good : (curve a b c).Δ≠0) : Function.Surjective (rootTable good) := by
  rintro ⟨p,hp⟩
  cases p with
  | zero => exact ⟨none,rfl⟩
  | @some x y h =>
    obtain rfl := y_zero odd h hp
    have hx : x∈roots a b c := (mem_roots ..).mpr ((root_iff ..).mp
      (by simpa only [zero_pow (by decide : 2 ≠ 0)] using (on_curve good x 0).mp h))
    exact ⟨some ⟨x,hx⟩,rfl⟩

theorem torsion_card {a b c : K} (odd : ringChar K≠2) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    Nat.card (twoTorsion (curve a b c).toAffine.Point) = 4 := by
  classical
  let good := smooth odd ab ac bc
  rw [←Nat.card_congr (Equiv.ofBijective (rootTable good)
      ⟨rootTable_injective good,rootTable_surjective odd good⟩),Nat.card_eq_fintype_card,
      Fintype.card_option,Fintype.card_coe]
  simp [roots,ab,ac,bc]

theorem four_dvd_points [Fintype K] [DecidableEq K] {a b c : K}
    (odd : ringChar K≠2) (ab : a≠b) (ac : a≠c) (bc : b≠c) : 4 ∣ points (cubic a b c) := by
  rw [← card_points (smooth odd ab ac bc),←torsion_card odd ab ac bc]
  apply AddSubgroup.card_addSubgroup_dvd_card

theorem prime_residue (p : ℕ) [Fact p.Prime] (one : p%4=1) {a b c : ZMod p}
    (ab : a≠b) (ac : a≠c) (bc : b≠c) : trace (cubic a b c)%4=2 := by
  have odd : ringChar (ZMod p)≠2 := by rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨k,h⟩ := four_dvd_points odd ab ac bc
  rw [trace,ZMod.card,h]
  omega

theorem legendre_ne_zero (p : ℕ) [Fact p.Prime] (one : p%4=1) {parameter : ZMod p}
    (nonzero : parameter≠0) (nonunit : parameter≠1) : trace (legendre parameter)≠0 := by
  have h := prime_residue p one zero_ne_one nonzero.symm nonunit.symm
  change trace (cubic 0 1 parameter)≠0
  omega

end PhysicalPnp.SplitCubicTrace
