import Std

namespace HiddenArcsAfterDisablingFreeParityProducts

inductive Reach {V : Type} (edge : V → V → Prop) (s : V) : V → Prop where
  | start : Reach edge s s
  | step {x y} : Reach edge s x → edge x y → Reach edge s y

structure Model {V : Type} (bar : V → V) (arc : V → V → Prop)
    (unit : V → Prop) (x : V → Bool) : Prop where
  opp : ∀ v, x (bar v) = !(x v)
  step : ∀ a b, arc a b → x a = true → x b = true
  fixed : ∀ a, unit a → x a = true

-- The implication is entailed even with the unit requirements in place.
-- Only the genuine binary clauses are used as edges of the resulting walk.
theorem connects {V : Type} (bar : V → V) (arc : V → V → Prop)
    (unit : V → Prop) (p q : V) [DecidablePred (Reach arc p)]
    (inv : ∀ v, bar (bar v) = v)
    (dual : ∀ a b, arc a b → arc (bar b) (bar a))
    (left : ∃ x, Model bar arc unit x ∧ x p = true)
    (right : ∃ y, Model bar arc unit y ∧ y q = false)
    (sound : ∀ x, Model bar arc unit x → x p = true → x q = true) :
    Reach arc p q := by
  obtain ⟨x,hx,hp⟩ := left
  obtain ⟨y,hy,hq⟩ := right
  have pass : ∀ v, Reach arc p v → x v = true := by
    intro v path
    induction path with
    | start => exact hp
    | step _ edge prev => exact hx.step _ _ edge prev
  have separate : ∀ v, x v = true → ¬Reach arc p (bar v) := by
    intro v vt w
    have h := pass _ w
    rw [hx.opp,vt] at h
    contradiction
  let z := fun v => if Reach arc p v then true else
    if Reach arc p (bar v) then false else y v
  have hz : Model bar arc unit z := by
    constructor
    · intro v
      unfold z
      by_cases h : Reach arc p v
      · have off := separate v (pass _ h)
        rw [if_neg off,inv,if_pos h,if_pos h]
        rfl
      · rw [inv,if_neg h,if_neg h]
        by_cases b : Reach arc p (bar v)
        · rw [if_pos b,if_pos b]
          rfl
        · rw [if_neg b,if_neg b,hy.opp]
    · intro a b e za
      unfold z at za ⊢
      by_cases t : Reach arc p b
      · exact if_pos t
      · have s : ¬Reach arc p a := fun h => t (.step h e)
        rw [if_neg s] at za
        have na : ¬Reach arc p (bar a) := by
          intro h
          rw [if_pos h] at za
          contradiction
        have nb : ¬Reach arc p (bar b) := fun h => na (.step h (dual a b e))
        rw [if_neg t,if_neg nb]
        rw [if_neg na] at za
        exact hy.step _ _ e za
    · intro a u
      unfold z
      rw [if_neg (separate a (hx.fixed _ u)),hy.fixed _ u,ite_self]
  have zt := sound z hz (if_pos Reach.start)
  by_cases arrived : Reach arc p q
  · exact arrived
  · unfold z at zt
    rw [if_neg arrived,hq,ite_self] at zt
    contradiction

#print axioms connects

end HiddenArcsAfterDisablingFreeParityProducts
