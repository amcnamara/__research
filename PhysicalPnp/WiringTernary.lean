import PhysicalPnp.WiringResidue
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Fin

/-! Positive exact-one junctions as an affine space over F₃ avoiding coordinate
hyperplanes. For the finite-field arrangement perspective see C. Athanasiadis,
*Characteristic Polynomials of Subspace Arrangements and Finite Fields*,
Advances in Mathematics 122 (1996), https://doi.org/10.1006/aima.1996.0059. -/
namespace PhysicalPnp.WiringTernary

open SharingCircle (Triple)
open WiringResidue (Wiring formula)
abbrev Scalar := ZMod 3
abbrev Point (d : ℕ) := Fin d→Scalar

def lift (b : Bool) : Scalar := if b then 2 else 1
def lower (q : Scalar) : Bool := decide (q=2)

theorem lower_lift : ∀b : Bool,lower (lift b)=b := by decide
theorem lift_ne : ∀b : Bool,lift b≠0 := by decide
theorem lift_lower : ∀q : Scalar,q≠0 → lift (lower q)=q := by decide

def Satisfies (W : Wiring V) (v : V→Scalar) := ∀t∈W,v t.a+v t.b+v t.c=1
def NowhereZero (v : V→Scalar) := ∀i,v i≠0

theorem junction (t : Triple V) (x : V→Bool) :
    t.Holds x ↔ lift (x t.a)+lift (x t.b)+lift (x t.c)=1 := by
  have finite : ∀a b c : Bool,a.toNat+b.toNat+c.toNat=1 ↔ lift a+lift b+lift c=1:=by decide
  exact finite ..

theorem lift_models (W : Wiring V) (x : V→Bool) :
    (formula W).eval x=true ↔ Satisfies W (lift ∘ x) := by
  rw [WiringResidue.checks]
  exact forall₂_congr (fun t _=>junction t x)

theorem lower_models (W : Wiring V) (v : V→Scalar) (sat : Satisfies W v) (nz : NowhereZero v) :
    (formula W).eval (lower ∘ v)=true := by
  apply (lift_models ..).mpr
  simpa only [Function.comp_assoc,Function.comp_def,lift_lower _ (nz _)] using sat

theorem raw_iff (W : Wiring (Fin n)) : HistoryCNF.BinarySAT (HistoryCNF.serialize (formula W)) ↔
    ∃v, Satisfies W v ∧ NowhereZero v := by
  rw [HistoryCNF.serialize_sat_iff]
  exact ⟨fun ⟨x,h⟩=>⟨_,(lift_models W x).mp h,fun i=>lift_ne (x i)⟩,
    fun ⟨v,h,nz⟩=>⟨_,lower_models W v h nz⟩⟩

theorem translate (W : Wiring V) (v : V→Scalar) (h : Satisfies W v) (c : Scalar) :
    Satisfies W (fun i=>v i+c) := by
  have vanish : ∀a : Scalar,a+a+a=0:=by decide
  intro t ht
  calc
    _=(v t.a+v t.b+v t.c)+(c+c+c):=by ring
    _=1:=by rw [h t ht,vanish,add_zero]

/-- A common shift of an affine solution avoids zero iff its entries omit
a symbol. Thus every single coordinate of a nonempty full solution space
individually realizes all three field values. -/
theorem omit_iff (W : Wiring (Fin n)) :
    HistoryCNF.BinarySAT (HistoryCNF.serialize (formula W)) ↔
      ∃v, Satisfies W v ∧ ∃c,∀i,v i≠c := by
  rw [raw_iff]
  constructor
  · rintro ⟨v,h,nz⟩;exact ⟨v,h,0,nz⟩
  · rintro ⟨v,h,c,absent⟩
    exact ⟨_,translate W v h (-c),fun i=>by simpa [←sub_eq_add_neg] using sub_ne_zero.mpr (absent i)⟩

theorem all_symbols (W : Wiring V) (v : V→Scalar) (sat : Satisfies W v) (i : V) (c : Scalar) :
    ∃z,Satisfies W z ∧ z i=c :=
  ⟨_,translate W v sat (c-v i),by ring⟩

structure Form (d : ℕ) where
  bias : Scalar
  coef : Vector Scalar d
  deriving DecidableEq, Repr

namespace Form

def eval (A : Form d) (t : Point d) : Scalar := A.bias+∑i,A.coef.get i*t i
def const (c : Scalar) : Form d := ⟨c,Vector.replicate d 0⟩
def var (j : Fin d) : Form d := ⟨0,Vector.ofFn (fun i=>if i=j then 1 else 0)⟩
def add (A B : Form d) : Form d := ⟨A.bias+B.bias,Vector.ofFn (fun i=>A.coef.get i+B.coef.get i)⟩
def scale (s : Scalar) (A : Form d) : Form d := ⟨s*A.bias,Vector.ofFn (fun i=>s*A.coef.get i)⟩

@[simp] theorem const_eval (c : Scalar) (t : Point d) : (const c).eval t=c := by
  simp [const,eval,Vector.get]
@[simp] theorem var_eval (j : Fin d) (t : Point d) : (var j).eval t=t j := by
  simp [var,eval,Vector.get,ite_mul]
@[simp] theorem add_eval (A B : Form d) (t : Point d) : (add A B).eval t=A.eval t+B.eval t := by
  simp [add,eval,Vector.get,add_mul,Finset.sum_add_distrib]
  ring
@[simp] theorem scale_eval (s : Scalar) (A : Form d) (t : Point d) : (scale s A).eval t=s*A.eval t := by
  simp [scale,eval,Vector.get,mul_add,Finset.mul_sum,mul_assoc]

theorem update_eval (A : Form d) (t : Point d) (j : Fin d) (s : Scalar) :
    A.eval (Function.update t j s)=A.eval t + A.coef.get j*(s-t j) := by
  have h (i : Fin d) : Function.update t j s i=t i+(if i=j then s-t j else 0) := by
    by_cases e:i=j
    · subst i;simp
    · simp [e,Function.update_of_ne e]
  simp [eval,h,mul_add,Finset.sum_add_distrib,mul_ite]
  ring

end Form

abbrev Chart (n d : ℕ) := Vector (Form d) n
def realize (C : Chart n d) (t : Point d) (i : Fin n) := (C.get i).eval t
def identity (n : ℕ) : Chart n n := Vector.ofFn Form.var

@[simp] theorem realize_identity (t : Point n) : realize (identity n) t=t := by
  funext i;simp [realize,identity,Vector.get]

end PhysicalPnp.WiringTernary
