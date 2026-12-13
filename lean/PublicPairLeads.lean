import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Roots

open Polynomial
namespace PublicPairLeads

theorem recover {K H : Type} [Field K] [Fintype K]
    (p q : K[X]) (hp : p.natDegree < Fintype.card K) (hq : q.natDegree < Fintype.card K)
    (B : K → H → ZMod 2) (R : H → H) (lead : H → Prop)
    (sep : ∀ x y, (∀ h, B x h = B y h) → x = y)
    (cyc : ∀ x h, B x (R (R h)) = B x h + B x (R h))
    (cov : ∀ h, ∃ u, lead u ∧ (h = u ∨ h = R u ∨ h = R (R u)))
    (heads : ∀ z u, lead u →
      (B (p.eval z) u, B (p.eval z) (R u)) = (B (q.eval z) u, B (q.eval z) (R u))) :
    p = q := by
  have evals : ∀ z, p.eval z = q.eval z := by
    intro z
    apply sep
    intro h
    obtain ⟨u, hu, ht⟩ := cov h
    have he := Prod.mk.inj (heads z u hu)
    rcases ht with rfl | rfl | rfl
    · exact he.1
    · exact he.2
    · rw [cyc (p.eval z) u, cyc (q.eval z) u, he.1, he.2]
  apply sub_eq_zero.mp
  exact eq_zero_of_natDegree_lt_card_of_eval_eq_zero (p - q)
    (f := fun x : K => x) (fun _ _ h => h) (by intro i; simp [evals])
    ((natDegree_sub_le p q).trans_lt (max_lt hp hq))

#print axioms recover
end PublicPairLeads
