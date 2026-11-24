import PhysicalPnp.TourSwitchWeightFactors
import PhysicalPnp.TourSwitchPaired

/-! An independently named left and right switch at every three-lane block.
Changing both natural switches creates a fixed point. Consequently each block
contributes three local monomials, with the omitted term determined by the
relative orientation of the chosen base cover. -/
namespace PhysicalPnp.TourSwitchWeights.Paired

open TourSwitchLaneIndex (Block)
open MvPolynomial (X)
abbrev Key (m : ℕ) := Fin 2 × Block m

def pattern (use : Key m→Bool) : TourSwitchPaired.Pattern m :=
  (fun i=>use (0,i),fun i=>use (1,i))

@[simp] theorem choice_pattern (use : Key m→Bool) (l : Fin 2) (i : Block m) :
    TourSwitchPaired.choice (pattern use) l i=use (l,i) := by fin_cases l <;> rfl

def Allowed (base use : Key m→Bool) : Prop :=
  ∀ i, (use (0,i) ^^ base (0,i))=true → (use (1,i) ^^ base (1,i))=false

instance (base use : Key m→Bool) : Decidable (Allowed base use) := by unfold Allowed; infer_instance

def value {R : Type*} [One R] (b : Bool) (z : R) := if b then z else 1

/-- In natural orientation the allowed logical pairs are 00, 10 and 01.
Each bit of the base changes which of those pairs carries a variable. -/
def factor {R : Type*} [CommSemiring R] (a b : Bool) (x y : R) : R :=
  value a x*value b y + value (!a) x*value b y + value a x*value (!b) y

@[simp] theorem factor_false {R : Type*} [CommSemiring R] (x y : R) :
    factor false false x y=1+x+y := by simp [factor,value]

def table {R : Type*} [CommSemiring R] (base : Key m→Bool) (z : Key m→R) : R :=
  ∑ use : Key m→Bool, if Allowed base use then ∏ k, value (use k) (z k) else 0

private def pairWords (m : ℕ) : (Key m→Bool) ≃ (Block m→Bool×Bool) where
  toFun u i := (u (0,i),u (1,i))
  invFun w k := if k.1=0 then (w k.2).1 else (w k.2).2
  left_inv u := by funext ⟨k,i⟩; fin_cases k <;> rfl
  right_inv w := by funext i; rfl

private def localTerm {R : Type*} [CommSemiring R] (a b : Bool) (x y : R) (u : Bool×Bool) :=
  if (u.1 ^^ a)=true → (u.2 ^^ b)=false then value u.1 x*value u.2 y else 0

private theorem local_sum {R : Type*} [CommSemiring R] (a b : Bool) (x y : R) :
    (∑ u : Bool×Bool, localTerm a b x y u)=factor a b x y := by
  cases a <;> cases b <;>
    simp [Fintype.sum_prod_type,Fintype.sum_bool,localTerm,factor,value,add_comm,add_left_comm,add_assoc]

private theorem row {R : Type*} [CommSemiring R] (base use : Key m→Bool) (z : Key m→R) :
    (∏ i, localTerm (base (0,i)) (base (1,i)) (z (0,i)) (z (1,i)) (pairWords m use i))=
      if Allowed base use then ∏ k, value (use k) (z k) else 0 := by
  by_cases ok : Allowed base use
  · rw [if_pos ok]
    have part : (∏ k : Key m, value (use k) (z k)) =
        ∏ i : Block m, (value (use (0,i)) (z (0,i))*value (use (1,i)) (z (1,i))) := by
      rw [Fintype.prod_prod_type,Fin.prod_univ_two,Finset.prod_mul_distrib]
    rw [part]
    exact Finset.prod_congr rfl fun i _=>if_pos (ok i)
  · obtain ⟨i,fail⟩ := not_forall.mp ok
    rw [if_neg ok]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg fail)

set_option maxHeartbeats 900000 in
theorem table_product {R : Type*} [CommSemiring R] (base : Key m→Bool) (z : Key m→R) :
    table base z=∏ i : Block m, factor (base (0,i)) (base (1,i)) (z (0,i)) (z (1,i)) := by
  let f (i : Block m) := localTerm (base (0,i)) (base (1,i)) (z (0,i)) (z (1,i))
  unfold table
  calc
    _ = ∑ use : Key m→Bool, ∏ i, f i (pairWords m use i) :=
      Finset.sum_congr rfl fun u _=>(row base u z).symm
    _ = ∑ w : Block m→Bool×Bool, ∏ i, f i (w i) :=
      (pairWords m).sum_comp (fun w=>∏ i, f i (w i))
    _ = ∏ i, ∑ u : Bool×Bool, f i u := (Fintype.prod_sum f).symm
    _ = _ := Finset.prod_congr rfl fun i _=>local_sum (base (0,i)) (base (1,i)) (z (0,i)) (z (1,i))

open Classical in
/-- The marked sum uses the actual three-lane permutations for every mask. -/
theorem natural_tours (m : ℕ) :
    (∑ u : Key m→Bool, if (TourSwitchPaired.step (pattern u)).IsCycleOn Set.univ
      then MvPolynomial.monomial (exponent u) (1 : ZMod 2) else 0)=
      ∏ i : Block m, (1+X (0,i)+X (1,i) : MvPolynomial (Key m) (ZMod 2)) := by
  let zero : Key m→Bool := fun _=>false
  have ok (u : Key m→Bool) : (TourSwitchPaired.step (pattern u)).IsCycleOn Set.univ ↔ Allowed zero u := by
    simpa [pattern,zero,Allowed,TourSwitchLaneDialogue.apart] using TourSwitchPaired.step_tour (pattern u)
  calc
    _ = table zero X := by
      apply Finset.sum_congr rfl
      intro use _
      simp only [ok,monomial_marking,map_one,one_mul,marking,value]
    _ = _ := by rw [table_product]; simp only [zero,factor_false]

end PhysicalPnp.TourSwitchWeights.Paired
