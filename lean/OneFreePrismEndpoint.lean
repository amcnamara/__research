import Mathlib.Tactic

namespace OneFreePrismEndpoint

/-- X has seven closed partners, Y cannot be full, and its middle
    positions meet W in suffix order. -/
def ok (clear : ℕ → Prop) (a b c x y w : ℕ) : Prop :=
  a+b+c ≤ 1 ∧ x ≤ 7 ∧ y ≤ 4 ∧ w ≤ 2 ∧
  (a = 1 → x = 7) ∧ (b = 1 → y = 4) ∧ (c = 1 → w = 2) ∧
  (0 < x → a+c = 1) ∧ (0 < y → b+c = 1) ∧ (0 < w → a+b = 1) ∧
  y < 4 ∧ (3 ≤ y → w < 2) ∧ (2 ≤ y → w = 0) ∧ clear x

theorem modes (clear : ℕ → Prop) (vac : clear 0) (a b c x y w : ℕ) :
    ok clear a b c x y w ↔
      (a = 0 ∧ b = 0 ∧ c = 0 ∧ x = 0 ∧ y = 0 ∧ w = 0) ∨
      (a = 1 ∧ b = 0 ∧ c = 0 ∧ x = 7 ∧ y = 0 ∧ w ≤ 2 ∧ clear 7) := by
  unfold ok
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,root⟩
    by_cases eq : x = 7
    · subst x
      exact Or.inr ⟨by omega,by omega,by omega,rfl,by omega,by omega,root⟩
    · left
      omega
  · rintro (⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,_,h⟩)
    · exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,
             by omega,by omega,by omega,by omega,by omega,by omega,vac⟩
    · exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,
             by omega,by omega,by omega,by omega,by omega,by omega,h⟩

noncomputable def odds (u : ℝ) := u^5*(1+(1+3*((1+u^6)⁻¹)^6)⁻¹)
noncomputable def output (u : ℝ) := odds u/(1+odds u)

theorem normalize (Z D : ℝ) (hz : 0 < Z) (hd : 0 ≤ D) :
    let a := Z^46
    let b := Z^10 * (Z^6+D^6)^6
    let c := Z^41 * D^5
    let d := Z^5 * D^5 * (Z^6+D^6)^6
    let u := D/Z
    let t := u^5*(1+(1+3*((1+u^6)⁻¹)^6)⁻¹)
    (3*c+2*d)/(3*a+b+3*c+2*d) = t/(1+t) := by
  dsimp
  have h : 0 < Z^6+D^6 := by positivity
  field_simp
  ring

theorem increases {u v : ℝ} (hu : 0 ≤ u) (le : u ≤ v) : output u ≤ output v := by
  have hv := hu.trans le
  have a : 0 ≤ odds u := by unfold odds; positivity
  have b : 0 ≤ odds v := by unfold odds; positivity
  have c : odds u ≤ odds v := by
    unfold odds
    gcongr
  unfold output
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [c]

theorem high_input {r : ℝ} (h : 733908/1000000 ≤ r) :
    output ((1+r)⁻¹) + 1/4 + 1/1000000 < 3284/10000 - 21/10000 := by
  have hr : 0 ≤ r := by linarith
  have le : (1+r)⁻¹ ≤ ((1:ℝ)+733908/1000000)⁻¹ := by gcongr
  have cmp := increases (by positivity) le
  refine lt_of_le_of_lt (add_le_add_right (add_le_add_right cmp (1/4)) (1/1000000)) ?_
  norm_num [output, odds]

theorem low_input {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 63817/1000000) :
    3284/10000 + 21/10000 < output ((1+r)⁻¹) - 1/4 - 1/1000000 := by
  have le : ((1:ℝ)+63817/1000000)⁻¹ ≤ (1+r)⁻¹ := by gcongr
  have cmp := increases (by positivity) le
  refine lt_of_lt_of_le ?_ (sub_le_sub_right (sub_le_sub_right cmp (1/4)) (1/1000000))
  norm_num [output, odds]

#print axioms modes
#print axioms normalize
#print axioms increases
#print axioms high_input
#print axioms low_input

end OneFreePrismEndpoint
