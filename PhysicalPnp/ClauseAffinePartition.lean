import PhysicalPnp.ClauseEnergyPolynomial
import PhysicalPnp.ClauseViolationMoments
import PhysicalPnp.Gibbs
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! An affine violation count is a minimum plus independent nonnegative
penalties. The factorization of its canonical assignment partition works
at arbitrary fugacity and with an arbitrary public list of coordinate pins. -/

namespace PhysicalPnp.ClauseAffinePartition

open LocalReferenceSpin (Formula)
open EqualityChainCut (violations)
open ClauseEnergyPolynomial (affine? unary choice bit)
open ClauseViolationMoments (Pins Extends)

def floorEnergy (F : Formula n) := violations F (choice F)
def gap (F : Formula n) (i : Fin n) := (unary F i).natAbs
def penalty (F : Formula n) (i : Fin n) (v : Bool) := if v=choice F i then 0 else gap F i

private theorem signed_bit (w : ℤ) (v : Bool) :
    w*bit v=w*bit (decide (w<0))+(if v=decide (w<0) then 0 else (w.natAbs:ℤ)) := by
  by_cases neg : w<0
  · cases v <;> simp [bit,neg,Int.natCast_natAbs,abs_of_neg neg]
  · cases v <;> simp [bit,neg,Int.natCast_natAbs,abs_of_nonneg (le_of_not_gt neg)]

theorem normal (F : Formula n) (aff : affine? F=true) (a : Fin n→Bool) :
    violations F a=floorEnergy F+∑ i,penalty F i (a i) := by
  apply Int.ofNat_inj.mp
  rw [Nat.cast_add,Nat.cast_sum,floorEnergy,ClauseEnergyPolynomial.affine_value F aff,
    ClauseEnergyPolynomial.affine_value F aff]
  rw [add_assoc,←Finset.sum_add_distrib]
  apply congrArg (ClauseEnergyPolynomial.constant F+·)
  apply Finset.sum_congr rfl
  intro i _
  simpa only [penalty,choice,ClauseEnergyPolynomial.choose,unary,gap,Nat.cast_ite,Nat.cast_zero] using
    signed_bit (unary F i) (a i)

def permits (pins : Pins n) (i : Fin n) (v : Bool) : Bool :=
  pins.all (fun p=>(p.1!=i) || (v==p.2))

theorem permits_iff (pins : Pins n) (i : Fin n) (v : Bool) :
    permits pins i v=true ↔ ∀ p∈pins,p.1=i → v=p.2 := by
  simp [permits,List.all_eq_true,or_iff_not_imp_left]

theorem extends_iff (pins : Pins n) (a : Fin n→Bool) :
    Extends pins a ↔ ∀ i,permits pins i (a i)=true := by
  constructor
  · intro ok i
    apply (permits_iff ..).mpr
    rintro p hp rfl
    exact ok _ hp
  · intro ok p hp
    exact (permits_iff ..).mp (ok p.1) p hp rfl

def localTerm [CommSemiring R] (pass : Bool) (w : ℕ) (z : R) : R := if pass then z^w else 0

theorem independent [CommSemiring R] (A : ℕ) (charge : Fin n→Bool→ℕ) (pins : Pins n) (z : R) :
    (∑ a : Fin n→Bool,if Extends pins a then z^(A+∑ i,charge i (a i)) else 0) =
      z^A*∏ i, (localTerm (permits pins i false) (charge i false) z+
        localTerm (permits pins i true) (charge i true) z) := by
  let term (i : Fin n) (v : Bool) := localTerm (permits pins i v) (charge i v) z
  have product : (∏ i, (term i false+term i true)) = ∑ a : Fin n→Bool, ∏ i,term i (a i) := by
    have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool)) term
    simpa only [Fintype.sum_bool,Fintype.piFinset_univ,add_comm] using h
  change _=z^A*∏i,(term i false+term i true)
  rw [product,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ok : Extends pins a
  · rw [if_pos ok,pow_add]
    congr 1
    simp only [term,localTerm,(extends_iff ..).mp ok,if_true,Finset.prod_pow_eq_pow_sum]
  · have forbidden := mt (extends_iff pins a).mpr ok
    push_neg at forbidden
    obtain ⟨i,fail⟩ := forbidden
    rw [if_neg ok,Finset.prod_eq_zero (Finset.mem_univ i) (by simp [term,localTerm,fail]),mul_zero]

theorem pinned [CommSemiring R] (F : Formula n) (aff : affine? F=true) (pins : Pins n) (z : R) :
    (∑ a : Fin n→Bool,if Extends pins a then z^(violations F a) else 0) =
      z^floorEnergy F * ∏ i, (localTerm (permits pins i false) (penalty F i false) z+
        localTerm (permits pins i true) (penalty F i true) z) := by
  simpa only [normal F aff] using independent (floorEnergy F) (penalty F) pins z

theorem unpinned [CommSemiring R] (F : Formula n) (aff : affine? F=true) (z : R) :
    (∑ a : Fin n→Bool,z^(violations F a))=z^floorEnergy F*∏ i,(1+z^(gap F i)) := by
  have each (i : Fin n) : localTerm (permits [] i false) (penalty F i false) z+
      localTerm (permits [] i true) (penalty F i true) z=1+z^(gap F i) := by
    cases h : choice F i <;> simp [permits,penalty,localTerm,h,add_comm]
  simpa only [Extends,List.not_mem_nil,IsEmpty.forall_iff,implies_true,if_true,each] using pinned F aff [] z

theorem partition (F : Formula n) (aff : affine? F=true) (z : ℚ) :
    Gibbs.partition (violations F) z=z^floorEnergy F*∏ i,(1+z^(gap F i)) := unpinned F aff z

end PhysicalPnp.ClauseAffinePartition
