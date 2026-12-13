import Mathlib.Tactic

namespace SixClosedPrismContacts

/-- The final two positions of X meet the middle of Y and the only position
of W. Its preceding six positions each have a closed partner. -/
def ok (clear : ℕ → Prop) (a b c x y w : ℕ) : Prop :=
  a+b+c ≤ 1 ∧ x ≤ 8 ∧ y ≤ 3 ∧ w ≤ 1 ∧
  (a = 1 → x = 8) ∧ (b = 1 → y = 3) ∧ (c = 1 → w = 1) ∧
  (0 < x → a+c = 1) ∧ (0 < y → b+c = 1) ∧ (0 < w → a+b = 1) ∧
  y < 3 ∧ (2 ≤ x → y < 2) ∧ (1 ≤ x → w = 0) ∧ clear (x-2)

theorem modes (clear : ℕ → Prop) (vac : clear 0) (a b c x y w : ℕ) :
    ok clear a b c x y w ↔
      (a = 0 ∧ b = 0 ∧ c = 0 ∧ x = 0 ∧ y = 0 ∧ w = 0) ∨
      (a = 1 ∧ b = 0 ∧ c = 0 ∧ x = 8 ∧ y = 0 ∧ w = 0 ∧ clear 6) := by
  unfold ok
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,root⟩
    by_cases eq : x = 8
    · subst x
      exact Or.inr ⟨by omega,by omega,by omega,rfl,by omega,by omega,root⟩
    · left
      omega
  · rintro (⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl,h⟩)
    · exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,
             by omega,by omega,by omega,by omega,by omega,by omega,vac⟩
    · exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,
             by omega,by omega,by omega,by omega,by omega,by omega,h⟩

noncomputable def output (u : ℝ) : ℝ := 2*u^5/(1+2*u^5+((1+u^6)⁻¹)^4)

theorem normalize (Z D : ℝ) (hz : 0 < Z) (hd : 0 ≤ D) :
    let a := Z^34
    let b := Z^10 * (Z^6+D^6)^4
    let c := 2*Z^5*D^5 * (Z^6+D^6)^4
    c/(a+b+c) = output (D/Z) := by
  dsimp [output]
  have h : 0 < Z^6+D^6 := by positivity
  field_simp
  ring

theorem increases {u v : ℝ} (hu : 0 ≤ u) (le : u ≤ v) : output u ≤ output v := by
  have hv := hu.trans le
  unfold output
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h : 2*u^5*(1+((1+v^6)⁻¹)^4) ≤ 2*v^5*(1+((1+u^6)⁻¹)^4) := by
    gcongr
  linarith only [h]

theorem high_input {r : ℝ} (h : 73/100 ≤ r) :
    output ((1+r)⁻¹) + 1/4 + 1/1000000 < 314875/1000000 - 1/10000 := by
  have hr : 0 ≤ r := by linarith
  have le : (1+r)⁻¹ ≤ ((1:ℝ)+73/100)⁻¹ := by gcongr
  have cmp := increases (by positivity) le
  refine lt_of_le_of_lt (add_le_add_right (add_le_add_right cmp (1/4)) (1/1000000)) ?_
  norm_num [output]

theorem low_input {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 65/1000) :
    314875/1000000 + 1/10000 < output ((1+r)⁻¹) - 1/4 - 1/1000000 := by
  have le : ((1:ℝ)+65/1000)⁻¹ ≤ (1+r)⁻¹ := by gcongr
  have cmp := increases (by positivity) le
  refine lt_of_lt_of_le ?_ (sub_le_sub_right (sub_le_sub_right cmp (1/4)) (1/1000000))
  norm_num [output]

#print axioms modes
#print axioms normalize
#print axioms increases
#print axioms high_input
#print axioms low_input

end SixClosedPrismContacts
