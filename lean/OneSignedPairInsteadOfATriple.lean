import Std

namespace OneSignedPairInsteadOfATriple

theorem cover (s u v e c : Bool) :
    (s && (u ^^ v ^^ e)) = false ↔
    (s && (u == c)) = (s && (v == (c ^^ e))) := by
  revert s u v e c
  decide

variable {I K : Type}

def valid (s u v e : I → Bool) : Prop :=
  ∀ i, (s i && (u i ^^ v i ^^ e i)) = false

def left (s u : I → Bool) (i : I) (c : Bool) : Bool :=
  s i && (u i == c)

def right (s v e : I → Bool) (i : I) (c : Bool) : Bool :=
  s i && (v i == (c ^^ e i))

def branch (s u v e : I → Bool) (key : I → Bool → K)
    (used : K → Prop) (value : K → Bool) : Prop :=
  ∀ i c, used (key i c) →
    left s u i c = value (key i c) ∧ right s v e i c = value (key i c)

theorem branches (s u v e : I → Bool) (key : I → Bool → K) (used : K → Prop)
    (covered : ∀ i, ∃ c, used (key i c))
    (same : valid s u v e → ∀ i c j d,
      key i c = key j d → left s u i c = left s u j d) :
    valid s u v e ↔ ∃ value, branch s u v e key used value := by
  classical
  constructor
  · intro ok
    let value := fun k => decide (∃ i c, key i c = k ∧ left s u i c = true)
    refine ⟨value, ?_⟩
    intro i c _
    have h : left s u i c = value (key i c) := by
      cases p : left s u i c with
      | true =>
        have pos : ∃ j d, key j d = key i c ∧ left s u j d = true := ⟨i,c,rfl,p⟩
        exact (decide_eq_true pos).symm
      | false =>
        have neg : ¬ ∃ j d, key j d = key i c ∧ left s u j d = true := by
          rintro ⟨j,d,equal,hit⟩
          rw [same ok j d i c equal, p] at hit
          contradiction
        exact (decide_eq_false neg).symm
    have eq : left s u i c = right s v e i c :=
      (cover _ _ _ _ c).mp (ok i)
    exact ⟨h, eq.symm.trans h⟩
  · rintro ⟨value, h⟩ i
    obtain ⟨c, hit⟩ := covered i
    obtain ⟨a,b⟩ := h i c hit
    exact (cover _ _ _ _ c).mpr (a.trans b.symm)

#print axioms cover
#print axioms branches

end OneSignedPairInsteadOfATriple
