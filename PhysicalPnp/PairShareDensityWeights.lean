import PhysicalPnp.PairShareDensityArchitecture
import PhysicalPnp.PairGroundIdentifiability

/-! Count the exact physical configurations rather than their mask labels.
The systematic coordinates identify every physical state with one logical
word and one anchor word. This gives joint frequencies both on an individual
logical fiber and under any nonnegative weighting of the logical words. -/
namespace PhysicalPnp.PairShareDensity
open PairGroundIdentifiability (jointMass)

variable {k n : ℕ}

theorem fiber_pair_count (m : Fin n→Mask k) (v : Fin n→Bool) (i j : Site k n) (a b : Bool) :
    (Finset.univ.filter (fun x : {p : Micro k n // decode m p=v}=>x.val i=a ∧ x.val j=b)).card=
      pairCount (supports m i) (supports m j) (offsets v i) (offsets v j) a b := by
  let test (x : {p : Micro k n // decode m p=v}) : ℕ := if x.val i=a ∧ x.val j=b then 1 else 0
  have counted := (fiberCoordinates m v).symm.sum_comp test
  change _=∑r : Anchor k,test ((fiberCoordinates m v).symm r)
  rw [counted]
  simp [test]

theorem rearrange (m : Fin n→Mask k) (f : Micro k n→ℚ) :
    (∑x,f x)=∑v,∑r : Anchor k,f (encode m v r) := by
  rw [←(coordinates m).symm.sum_comp f,Fintype.sum_prod_type]
  rfl

theorem partition (m : Fin n→Mask k) (w : (Fin n→Bool)→ℚ) :
    (∑x : Micro k n,w (decode m x))=2^k*∑v,w v := by
  rw [rearrange m]
  simp [Fintype.card_fun,Finset.mul_sum]

private theorem slice (m : Fin n→Mask k) (good : (∀i,m i≠∅ ∧ ∀a,m i≠{a}) ∧ Function.Injective m)
    (v : Fin n→Bool) (i j : Site k n) (a b : Bool) :
    (∑r : Anchor k,if encode m v r i=a ∧ encode m v r j=b then (1:ℚ) else 0)=
      (if i=j then (if a=b then 1/2 else 0) else 1/4)*(2:ℚ)^k := by
  have flat := (flat_data_iff m v).mpr good i j a b
  have scaled := (div_eq_iff (show (2:ℚ)^k≠0 by positivity)).mp flat
  simpa only [pairCount,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,encode] using scaled

theorem weighted_joint (m : Fin n→Mask k) (good : (∀i,m i≠∅ ∧ ∀a,m i≠{a}) ∧ Function.Injective m)
    (w : (Fin n→Bool)→ℚ) (i j : Site k n) (a b : Bool) :
    jointMass (fun x=>w (decode m x)) i j a b=
      (if i=j then (if a=b then 1/2 else 0) else 1/4)*(∑x,w (decode m x)) := by
  let q : ℚ := if i=j then (if a=b then 1/2 else 0) else 1/4
  change (∑x : Micro k n,if x i=a ∧ x j=b then w (decode m x) else 0)=q*(∑x,w (decode m x))
  rw [rearrange m,partition,←mul_assoc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp only [decode_encode]
  rw [←show (∑r : Anchor k,if encode m v r i=a ∧ encode m v r j=b then (1:ℚ) else 0)=q*2^k from
    slice m good v i j a b,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hit : encode m v r i=a ∧ encode m v r j=b <;> simp [hit]

theorem probability (m : Fin n→Mask k) (good : (∀i,m i≠∅ ∧ ∀a,m i≠{a}) ∧ Function.Injective m)
    (w : (Fin n→Bool)→ℚ) (positive : 0<∑x : Micro k n,w (decode m x)) (i j : Site k n) (a b : Bool) :
    jointMass (fun x=>w (decode m x)) i j a b/(∑x,w (decode m x))=
      if i=j then (if a=b then 1/2 else 0) else 1/4 :=
  (div_eq_iff positive.ne').mpr (weighted_joint m good w i j a b)

theorem layout_probability (fit : n≤k.choose 2) (w : (Fin n→Bool)→ℚ)
    (positive : 0<∑x : Micro k n,w (decode (layout fit) x)) (i j : Site k n) (a b : Bool) :
    jointMass (fun x=>w (decode (layout fit) x)) i j a b/(∑x,w (decode (layout fit) x))=
      if i=j then (if a=b then 1/2 else 0) else 1/4 :=
  probability (layout fit) ((flat_data_iff _ (fun _=>false)).mp (layout_flat fit _)) w positive i j a b

end PhysicalPnp.PairShareDensity
