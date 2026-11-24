import PhysicalPnp.TourSwitchWeights

/-! Sum over rooted cuts after independently summing the two local choices
at each orbit of the switch. A scalar specialization requires a homomorphism
from the characteristic-two coefficient ring. -/
namespace PhysicalPnp.TourSwitchWeights

open TourSwitchParse (Board Directory)
open TourSwitchCutParity (Color paint Consistent weight)
open MvPolynomial (C X monomial)

variable {B : Board (n+1)}

/-- Check only outgoing edges whose source belongs to this switch orbit. -/
def Agrees (D : Directory B) (c : Color n) (r : D.Root) (toggle : Bool) : Prop :=
  ∀ i, D.atRoot i=r → paint c (B.base (if toggle then B.switch i else i))=paint c i

instance (D : Directory B) (c : Color n) (r : D.Root) (b : Bool) : Decidable (Agrees D c r b) := by
  unfold Agrees; infer_instance

def group (D : Directory B) (c : Color n) (r : D.Root) (b : Bool) : ZMod 2 :=
  if Agrees D c r b then 1 else 0

theorem consistency_iff (D : Directory B) (c : Color n) (use : D.Root→Bool) :
    Consistent (successor D use) c ↔ ∀ r, Agrees D c r (use r) := by
  constructor
  · intro h r i atRoot
    simpa only [successor_apply,atRoot] using h i
  · intro all i
    exact all (D.atRoot i) i rfl

theorem group_product (D : Directory B) (c : Color n) (use : D.Root→Bool) :
    (∏ r, group D c r (use r))=weight (successor D use) c := by
  classical
  by_cases all : ∀ r, Agrees D c r (use r)
  · simp [group,all,weight,(consistency_iff D c use).2 all]
  · obtain ⟨r,h⟩ := not_forall.mp all
    have zero : group D c r (use r)=0 := if_neg h
    rw [Finset.prod_eq_zero (Finset.mem_univ r) zero,weight,if_neg (mt (consistency_iff D c use).mp all)]

noncomputable def marking {ι : Type*} [Fintype ι] (use : ι→Bool) : MvPolynomial ι (ZMod 2) :=
  ∏ r, if use r then X r else 1

private theorem exponent_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (use : ι→Bool) :
    exponent use = ∑ r, Finsupp.single r (if use r then 1 else 0) := by
  ext r
  simp [Finsupp.finset_sum_apply,Finsupp.single_apply]

theorem monomial_marking {ι : Type*} [Fintype ι] (use : ι→Bool) (a : ZMod 2) :
    monomial (exponent use) a=C a*marking use := by
  classical
  rw [exponent_sum,MvPolynomial.monomial_sum_index,marking]
  apply congrArg (C a * ·)
  apply Finset.prod_congr rfl
  intro r _
  rw [←MvPolynomial.X_pow_eq_monomial]
  cases h : use r <;> simp [h]

private theorem expand_color (D : Directory B) (c : Color n) :
    (∏ r : D.Root, ((C (group D c r false) : MvPolynomial D.Root (ZMod 2))+X r*C (group D c r true))) =
      ∑ use : D.Root→Bool, C (weight (successor D use) c)*marking use := by
  classical
  let f (r : D.Root) (b : Bool) : MvPolynomial D.Root (ZMod 2) :=
    C (group D c r b)*(if b then X r else 1)
  calc
    _ = ∏ r, ∑ b : Bool, f r b := by
      apply Finset.prod_congr rfl
      intro r _
      simp [f,Fintype.sum_bool,add_comm,mul_comm]
    _ = ∑ use : D.Root→Bool, ∏ r, f r (use r) := Fintype.prod_sum f
    _ = _ := by
      apply Finset.sum_congr rfl
      intro use _
      simp only [f,Finset.prod_mul_distrib,←map_prod,group_product,marking]

/-- The weighted Cut & Count identity in the formal polynomial ring. Both
choices use the same coloring, and each variable marks exactly one orbit. -/
theorem factorization (D : Directory B) :
    (∑ c : Color n, ∏ r : D.Root, ((C (group D c r false) : MvPolynomial D.Root (ZMod 2))+
      X r*C (group D c r true)))=polynomial D := by
  classical
  simp_rw [expand_color]
  rw [Finset.sum_comm,polynomial]
  apply Finset.sum_congr rfl
  intro use _
  rw [←Finset.sum_mul,←map_sum,TourSwitchCutParity.tour_parity,monomial_marking,flag_eq]

theorem evaluate {R : Type*} [CommSemiring R] (φ : ZMod 2 →+* R) (D : Directory B) (z : D.Root→R) :
    MvPolynomial.eval₂Hom φ z (polynomial D)=
      ∑ c : Color n, ∏ r : D.Root, (φ (group D c r false)+z r*φ (group D c r true)) := by
  rw [←factorization]
  simp only [map_sum,map_prod,map_add,map_mul,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X']

end PhysicalPnp.TourSwitchWeights
