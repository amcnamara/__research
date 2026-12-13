import SwappingCubicSatLabels

/-! Every retained test has its own restricted set of labels, cubic
representative, and segment. Only the common initial domain and encoder
are shared between trials. Additional signed feasibility is an explicit
hypothesis, with its support fixed for the certificate. -/
namespace RecheckingCubicSatPins
open ShortParity RejectedCubicProjection SwappingCubicSatLabels

abbrev Domain (n : Nat) := Fin n → Prop
variable {n : Nat}

def Included (D E : Domain n) := ∀ i, D i → E i

/-- The extra conflicts force any unavailable label to have all fibers zero. -/
def restricted (R : Rules n) (D : Domain n) : Rules n where
  one := R.one
  block := R.block
  conflict i j := R.conflict i j ∨ ¬D i ∨ ¬D j

theorem loosen {D E : Domain n} {R : Rules n} {T : Cubic n}
    (h : Included D E) (t : Legal (restricted R D) T) :
    Legal (restricted R E) T := by
  refine ⟨t.mass, t.blocks, t.idem, ?_⟩
  intro i j hij
  apply t.conflicts i j
  rcases hij with bad | absent | absent
  · exact Or.inl bad
  · exact Or.inr (Or.inl (fun hd => absent (h i hd)))
  · exact Or.inr (Or.inr (fun hd => absent (h j hd)))

theorem fewer_rejections {D E : Domain n} {R : Rules n} {x : Mask n}
    (h : Included D E) (bad : Rejected (restricted R E) x) :
    Rejected (restricted R D) x := by
  intro good
  obtain ⟨T, t, z⟩ := good
  exact bad ⟨T, loosen h t, z⟩

def Segment (R : Rules n) (T : Cubic n) (x : Mask n) : Prop :=
  ∃ (m : Nat) (A B : Nat → Mask m) (h : Mask m) (u : Nat → Mask n),
    (∀ i, i < 4*m → Free R T (u i)) ∧
    Recurrent (2*m) (fun i => sx (A i) (B i)) ∧
    (∀ i, i < 4*m → dot (sx (A i) (B (place m i))) h = dot x (u i)) ∧
    (∀ j, ∃ v, Span (differences m A) v ∧ dot v h = x j)

def agrees (R : Rules n) (T : Cubic n) (x : Mask n) :=
  ∀ s t, T.p x s t = T.p R.one s t

/-- Ordinary rows are handled by a segment. At the two special field
points the tensor either kills the probe or already obeys its matrix equation. -/
def safe (R : Rules n) (T : Cubic n) (x : Mask n) :=
  agrees R T x ∨ (∀ s t, T.p x s t = false) ∨ Segment R T x

theorem matrix_eq {D E : Domain n} {R : Rules n} {x : Mask n} {T : Cubic n}
    (h : Included D E) (t : Legal (restricted R D) T)
    (control : safe (restricted R D) T x) (bad : Rejected (restricted R E) x) :
    agrees R T x := by
  have neg := fewer_rejections h bad
  rcases control with ok | killed | seg
  · exact ok
  · exact False.elim (neg ⟨T, t, killed⟩)
  · obtain ⟨_, _, _, _, _, free, recur, obs, gen⟩ := seg
    exact False.elim (none_rejected t free recur obs gen neg)

structure Test (n : Nat) where
  R : Rules n
  address : Mask n → Prop
  compatible : Fin n → Domain n
  -- A signed solution with rational support contained in the argument
  -- domain and reducing to the displayed cubic tensor.
  lifted : Domain n → Cubic n → Prop

def trial (P : Test n) (A : Domain n) (i : Fin n) : Domain n :=
  fun j => A j ∧ P.compatible i j

def passes (P : Test n) (A : Domain n) (i : Fin n) :=
  ∃ D T, Included D (trial P A i) ∧ P.lifted D T ∧ Legal (restricted P.R D) T ∧
    ∀ x, P.address x → Rejected (restricted P.R (trial P A i)) x → agrees P.R T x

def certificate (P : Test n) (C : Domain n) :=
  ∀ i, C i → ∃ D T, Included D (trial P C i) ∧ P.lifted D T ∧ Legal (restricted P.R D) T ∧
    ∀ x, P.address x → safe (restricted P.R D) T x

/-- A round may examine any subset of pins, in any order across rounds. -/
def Round (P : Test n) (A B : Domain n) :=
  Included B A ∧ ∀ i, A i → passes P A i → B i

theorem stable {C A B : Domain n} {P : Test n} (c : certificate P C)
    (a : Included C A) (s : Round P A B) : Included C B := by
  intro i hi
  obtain ⟨D,T,d,t,g,o⟩ := c i hi
  have h : Included D (trial P A i) := fun j hj => ⟨a j (d j hj).1, (d j hj).2⟩
  exact s.2 i (a i hi) ⟨D,T,h,t,g, fun x hx => matrix_eq h g (o x hx)⟩

theorem survives {C : Domain n} {P : Test n} (c : certificate P C)
    (A : Nat → Domain n) (start : Included C (A 0)) (step : ∀ j, Round P (A j) (A (j+1))) :
    ∀ j, Included C (A j) := by
  intro j
  induction j with
  | zero => exact start
  | succ k ih => exact stable c ih (step k)

#print axioms loosen
#print axioms fewer_rejections
#print axioms matrix_eq
#print axioms stable
#print axioms survives

end RecheckingCubicSatPins
