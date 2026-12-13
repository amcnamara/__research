import Mathlib.Tactic

namespace ForcedPrismExchange

variable {S T I K : Type}

/-- Source words agree inside the exchange. Outside it every alternative
    retains the entire word, and inside it each choice has its own pattern. -/
theorem inject (D : Set I) (x : S → I → Bool) (y : T → I → Bool)
    (q : K → I → Bool) (f : S × K → T)
    (faithful : Function.Injective x)
    (fixed : ∀ w v i, i ∈ D → x w i = x v i)
    (distinct : ∀ k l, (∀ i ∈ D, q k i = q l i) → k = l)
    (inside : ∀ w k i, i ∈ D → y (f (w,k)) i = q k i)
    (outside : ∀ w k i, i ∉ D → y (f (w,k)) i = x w i) :
    Function.Injective f := by
  rintro ⟨w,k⟩ ⟨v,l⟩ he
  apply Prod.ext
  · apply faithful
    funext i
    by_cases h : i ∈ D
    · exact fixed w v i h
    · change x w i = x v i
      rw [← outside w k i h, ← outside v l i h, he]
  · apply distinct k l
    intro i h
    rw [← inside w k i h, ← inside v l i h, he]

variable [Fintype S] [Fintype T] [Fintype K]

/-- The source can be either sign of the marker. -/
theorem charge (f : S × K → T) (inj : Function.Injective f) :
    Fintype.card S * Fintype.card K ≤ Fintype.card T := by
  simpa using Fintype.card_le_of_injective f inj

theorem unused (f : S × K → T) (inj : Function.Injective f)
    (d : T) (miss : ∀ w k, f (w,k) ≠ d) :
    Fintype.card S * Fintype.card K + 1 ≤ Fintype.card T := by
  have hd : d ∉ Set.range f := by
    rintro ⟨⟨w,k⟩,h⟩
    exact miss w k h
  have h := Fintype.card_lt_of_injective_of_not_mem f inj hd
  rw [Fintype.card_prod] at h
  exact h

/-- A whole omitted word among at most L matchings pays the missing margin. -/
theorem margin (a b L k : ℝ) (b₀ : 0 < a+b)
    (k₀ : 1 ≤ k) (cap : a+b ≤ L) (extra : k*a+1 ≤ b) :
    a/(a+b) ≤ (1-1/L)/(k+1) := by
  have h : 0 < L := b₀.trans_le cap
  rw [le_div_iff₀ (by linarith), div_mul_eq_mul_div, div_le_iff₀ b₀]
  have t : 1/L * (a+b) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h]
    simpa using cap
  linarith only [extra,t]

#print axioms inject
#print axioms charge
#print axioms unused
#print axioms margin
end ForcedPrismExchange
