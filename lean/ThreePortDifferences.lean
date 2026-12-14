import Std.Tactic

/- Read the coordinate of the first incidence. If the common difference
   is nonzero, one fixed edge occurs in exactly one endpoint per pair.
   The repeat condition rules out every distribution of three occurrences. -/
namespace ThreePortDifferences

variable {V : Type} [DecidableEq V]

def diff (a b x : V) : Bool := decide (a=x) ^^ decide (b=x)

def repeatFree (a b c d e f : V) : Prop :=
  ∀ x, (a=x ∧ b=x ∨ a=x ∧ c=x ∨ b=x ∧ c=x) →
    ¬(a=x ∧ b=x ∧ c=x) ∧ d≠x ∧ e≠x ∧ f≠x

theorem same_edge {a b c d e f : V}
    (left : repeatFree a b c d e f) (right : repeatFree d e f a b c)
    (h : ∀ x, diff a d x = diff b e x)
    (k : ∀ x, diff a d x = diff c f x) :
    a=d ∧ b=e ∧ c=f := by
  have one : a=d := by
    apply Decidable.byContradiction
    intro ad
    have da := Ne.symm ad
    have H := h a
    have K := k a
    by_cases ba : b=a
    · obtain ⟨none,_,_,fa⟩ := left a (.inl ⟨rfl,ba⟩)
      have ca : c≠a := fun ca => none ⟨rfl,ba,ca⟩
      simp [diff,da,ca,fa] at K
    have ea : e=a := by simpa [diff,da,ba] using H
    by_cases ca : c=a
    · exact (left a (.inr (.inl ⟨rfl,ca⟩))).2.2.1 ea
    have fa : f=a := by simpa [diff,da,ca] using K
    exact (right a (.inr (.inr ⟨ea,fa⟩))).2.1 rfl
  subst d
  refine ⟨rfl,?_,?_⟩
  · have t : e=b := by simpa [diff] using h b
    exact t.symm
  · have t : f=c := by simpa [diff] using k c
    exact t.symm

theorem two_lifts (a b c d : Bool) (h : (a ^^ b) = (c ^^ d)) :
    (a ^^ c) = (b ^^ d) ∧ (a ^^ d) = (b ^^ c) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

#print axioms same_edge
#print axioms two_lifts
end ThreePortDifferences
