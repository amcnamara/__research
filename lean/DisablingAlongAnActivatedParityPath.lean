import Std

namespace DisablingAlongAnActivatedParityPath

variable {I : Type}

inductive Demand (I : Type) where
  | pin : I → Bool → Demand I
  | edge : I → I → Bool → Demand I

def Demand.holds (r : Demand I) (v : I → Bool) : Prop :=
  match r with
  | .pin i b => v i = b
  | .edge i j b => (v i ^^ v j) = b

def Demand.inside (r : Demand I) (X : I → Prop) : Prop :=
  match r with
  | .pin i _ => X i
  | .edge i j _ => X i ∧ X j

theorem localTransfer {X : I → Prop} [DecidablePred X] (H : Demand I → Prop)
    (z w : I → Bool) (localWord : ∀ r, H r → r.holds w)
    (aligned : ∀ r, H r → r.inside X → r.holds z)
    (separated : ∀ i j b, H (.edge i j b) → (X i ↔ X j))
    (r : Demand I) (hr : r.inside X)
    (entails : ∀ v, (∀ s, H s → s.holds v) → r.holds v) : r.holds z := by
  let m := fun i => if X i then z i else w i
  have joined : ∀ s, H s → s.holds m := by
    intro s hs
    cases s with
    | pin i b =>
        by_cases h : X i
        · simpa only [Demand.holds,m,if_pos h] using aligned (.pin i b) hs h
        · simpa only [Demand.holds,m,if_neg h] using localWord _ hs
    | edge i j b =>
        have sep := separated i j b hs
        by_cases h : X i
        · have h' := sep.mp h
          simpa only [Demand.holds,m,if_pos h,if_pos h'] using
            aligned (.edge i j b) hs ⟨h,h'⟩
        · have h' : ¬X j := fun e => h (sep.mpr e)
          simpa only [Demand.holds,m,if_neg h,if_neg h'] using localWord _ hs
  have h := entails m joined
  cases r with
  | pin i b =>
      change X i at hr
      simpa only [Demand.holds,m,if_pos hr] using h
  | edge i j b =>
      change X i ∧ X j at hr
      simpa only [Demand.holds,m,if_pos hr.1,if_pos hr.2] using h

inductive Path (E : I → I → Bool → Prop) (i : I) : I → Prop where
  | self : Path E i i
  | step {j k b} : Path E i j → E j k b → Path E i k

theorem pinsTogether {E : I → I → Bool → Prop} {i j : I} (h : Path E i j)
    (x y : I → Bool) (hx : ∀ r s b, E r s b → (x r ^^ x s) = b)
    (hy : ∀ r s b, E r s b → (y r ^^ y s) = b)
    (agree : x i = y i) : x j = y j := by
  induction h with
  | self => exact agree
  | @step a b t _ edge ih =>
      have eq := (hx a b t edge).trans (hy a b t edge).symm
      rw [ih] at eq
      exact (show ∀ u v w : Bool, (u ^^ v) = (u ^^ w) → v = w by decide) _ _ _ eq

#print axioms localTransfer
#print axioms pinsTogether

end DisablingAlongAnActivatedParityPath
