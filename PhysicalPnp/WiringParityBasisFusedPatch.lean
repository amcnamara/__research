import PhysicalPnp.WiringParityBasisFused
import PhysicalPnp.WiringParityBasisFields
import PhysicalPnp.SharingCircleShape

/-! Closing two parallel auxiliary wires through the second EXACTLY-ONE
clause of the circle produces a weighted ternary COPY. A four-vertex
weighted planar graph realizes it in explicit exterior bases. -/
namespace PhysicalPnp.WiringParityBasis.Fused.Patch

def value (K : Type*) [CommSemiring K] : Tensor K := fun a b y =>
  ∑ l : Bool,∑ r : Bool,Fused.value K l r a b*exactOne K y l r

def weightedCopy (K : Type*) [CommSemiring K] : Tensor K := fun a b y =>
  if a=b ∧ b=y then (if a then 1 else 2) else 0

theorem contracted (K : Type*) [CommSemiring K] : value K=weightedCopy K := by
  funext a b y
  cases a <;> cases b <;> cases y <;> simp [value,Fused.value,exactOne,copy,weightedCopy,Fintype.sum_bool]
  ring

def localValues (x y l r : Bool) (s : SharingCircle.Site n) := ![x,y,l,r] s.2

def junction (K : Type*) [CommSemiring K] (e σ : SharingCircle.Order n) (j : SharingCircle.Junction n)
    (v : SharingCircle.Site n → Bool) :=
  let t := SharingCircle.triple e σ j
  exactOne K (v t.a) (v t.b) (v t.c)

/-- Both summed auxiliaries have precisely the two displayed incident
junctions. The data COPY contributes the two unsummed exterior ports. -/
theorem circle (K : Type*) [CommSemiring K] (e σ : SharingCircle.Order n) (i : Fin n) :
    SharingCircle.incident e σ (SharingCircle.left i)={(i,1),(i,2)} ∧
    SharingCircle.incident e σ (SharingCircle.right i)={(i,1),(i,2)} ∧
    ∀ a b y,(∑ x : Bool,∑ l : Bool,∑ r : Bool,copy K x a b *
      junction K e σ (i,1) (localValues x y l r) * junction K e σ (i,2) (localValues x y l r))=
      value K a b y := by
  refine ⟨SharingCircle.incident_left e σ i,SharingCircle.incident_right e σ i,?_⟩
  intro a b y
  rw [contracted]
  cases a <;> cases b <;> cases y <;> simp [junction,SharingCircle.triple,localValues,SharingCircle.data,
    SharingCircle.copy,SharingCircle.left,SharingCircle.right,exactOne,copy,Fintype.sum_bool,weightedCopy]
  ring

variable {K : Type*} [Field K]

theorem changed (A B C : Binary K) (x y z : Bool) :
    change A B C (value K) x y z=2*A x false*B y false*C z false + A x true*B y true*C z true := by
  rw [contracted]
  simp [change,Fintype.sum_bool,weightedCopy]
  ring

def first (K : Type*) [Field K] : Binary K := fun i j => if j then 2*hadamard K i true else hadamard K i false

theorem first_det : (first K).det= -4 := by simp [det_binary,first,hadamard]; ring

theorem regular (two : (2:K)≠0) : (first K).det≠0 ∧ (hadamard K).det≠0 := by
  rw [first_det,hadamard_det]
  exact ⟨neg_ne_zero.mpr (show (4:K)≠0 from (show (4:K)=2^2 by ring) ▸ pow_ne_zero 2 two),neg_ne_zero.mpr two⟩

theorem boundary (a b c : Bool) : change (first K) (hadamard K) (hadamard K) (value K) a b c=
    if (a ^^ b) ^^ c then 0 else 4 := by
  cases a <;> cases b <;> cases c <;> simp [changed,first,hadamard] <;> ring

/-- Cyclic order is `a, hub, b, c`. The spoke weights are four and the
chord from b to c has weight one. -/
def edges : Fin 4 → Fin 4 × Fin 4 := ![(0,1),(1,2),(1,3),(2,3)]

def interleaves (e f : Fin 4 × Fin 4) :=
  (e.1<f.1 ∧ f.1<e.2 ∧ e.2<f.2) ∨ (f.1<e.1 ∧ e.1<f.2 ∧ f.2<e.2)

theorem drawing : Function.Injective edges ∧ (∀ i,(edges i).1 < (edges i).2) ∧
    ∀ i j,¬interleaves (edges i) (edges j) := by
  unfold Function.Injective interleaves
  decide +kernel

abbrev Mask := Fin 4 → Bool

def degree (m : Mask) (v : Fin 4) :=
  ∑ i : Fin 4,if m i=true ∧ ((edges i).1=v ∨ (edges i).2=v) then 1 else 0

/-- Deleted terminals have degree zero, every remaining vertex has degree
one, and the hub is always present. -/
def perfect (a b c : Bool) (m : Mask) := decide (∀ v : Fin 4,degree m v=(!(![a,false,b,c] v)).toNat)

def edgeProduct (K : Type*) [CommSemiring K] (m : Mask) : K :=
  ∏ i : Fin 4,if m i=true ∧ i≠3 then 4 else 1

def graphValue (K : Type*) [CommSemiring K] (a b c : Bool) : K :=
  ∑ m : Mask,if perfect a b c m then edgeProduct K m else 0

private def chosen (a b c : Bool) : Mask := ![!a,a && !b,a && b && !c,(!a) && (!b) && (!c)]

private theorem perfect_iff : ∀ a b c m, perfect a b c m=true ↔ ((a ^^ b) ^^ c)=false ∧ m=chosen a b c := by
  decide +kernel

private theorem chosen_weight (a b c : Bool) (even : ((a ^^ b) ^^ c)=false) : edgeProduct K (chosen a b c)=4 := by
  cases a <;> cases b <;> cases c <;> simp_all [chosen,edgeProduct,Fin.prod_univ_succ]

theorem graph_entry (a b c : Bool) : graphValue K a b c = if (a ^^ b) ^^ c then 0 else 4 := by
  unfold graphValue
  simp_rw [perfect_iff]
  cases h : (a ^^ b) ^^ c <;> simp [h,chosen_weight (K:=K) a b c]

theorem planar_realization (two : (2:K)≠0) : (first K).det≠0 ∧ (hadamard K).det≠0 ∧
    change (first K) (hadamard K) (hadamard K) (value K)=graphValue K := by
  refine ⟨(regular two).1,(regular two).2,?_⟩
  funext a b c
  exact (boundary ..).trans (graph_entry ..).symm

theorem characteristic_two (two : (2:K)=0) (a b c : Bool) :
    value K a b c = if a && b && c then 1 else 0 := by
  rw [contracted]
  cases a <;> cases b <;> cases c <;> simp [weightedCopy,two]

/-- Three isolated terminals have a single empty edge subset of weight
one. Its degrees are zero at every vertex. -/
def isolated (K : Type*) [CommSemiring K] (a b c : Bool) : K :=
  ∑ _ : Fin 0 → Bool, if ∀ i : Fin 3, 0 = (!(![a,b,c] i)).toNat then 1 else 0

theorem isolated_realization (two : (2:K)=0) : value K=isolated K := by
  funext a b c
  rw [characteristic_two two]
  cases a <;> cases b <;> cases c <;> simp [isolated,Fin.forall_fin_succ]

theorem mixed_patch (A B C : Binary K) :
    mixed (change A B C (value K))=2*permanent A*B.det*C.det := by
  simp only [mixed,changed,permanent,det_binary]
  ring

/-- Individually realizing the patch leaves a constraint on adjoining
EXACTLY-ONE vertices when their shared edge uses dual exterior frames. -/
theorem residual_edge (two : (2:K)≠0) (A B C D E : Binary K)
    (a : A.det≠0) (b : B.det≠0) (c : C.det≠0) (d : D.det≠0) (e : E.det≠0) :
    ¬(Definite (change A B C (exactOne K)) ∧ Definite (change (dual A) D E (value K))) := by
  rintro ⟨clause,block⟩
  have h := mixed_zero _ block
  rw [mixed_patch] at h
  have p := (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right e)).resolve_right d)).resolve_left two
  rw [permanent_dual A a,div_eq_zero_iff] at p
  exact incompatible_measures A a (p.resolve_right (pow_ne_zero _ a)) (exactOne_axis A B C b c clause)

end PhysicalPnp.WiringParityBasis.Fused.Patch
