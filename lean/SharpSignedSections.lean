import SignedTriplePermissionSection

/-! A matching upper bound for each direction dimension. Only uniqueness
of the permission vector is assumed. Its truth witness need not be unique. -/

open Finset Module
namespace PermissionSection
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]

def accepts (x : Clause A → K) := ∃ y, works required x y

def singleton (x : Clause A → K) (U : Space (Clause A)) :=
  ∀ u ∈ U, accepts (x + u) ↔ u = 0

theorem lower (W : Space (Clause A)) (hv : 136 ≤ Fintype.card A) :
    ∃ U ≤ W, dim U = (dim W + 7) / 8 ∧ ∃ x, singleton x U := by
  obtain ⟨U, l, sz, x, y, h⟩ := signed_section W hv
  refine ⟨U, l, sz, x, ?_⟩
  intro u hu
  constructor
  · rintro ⟨z,hz⟩
    exact ((h u hu z).mp hz).1
  · intro eq
    exact ⟨y, (h u hu y).mpr ⟨eq, rfl⟩⟩

theorem dimension_floor {I : Type} [Fintype I] [DecidableEq I] (L : Finset I) :
    #L ≤ dim (van Lᶜ) := by
  have eq := seen_add (⊤ : Space I) Lᶜ
  have le := seen_le (⊤ : Space I) Lᶜ
  have d : dim (⊤ : Space I) = Fintype.card I := by
    rw [dim, finrank_top, finrank_pi]
  have := card_le_univ L
  rw [top_inf_eq] at eq
  rw [card_compl] at le
  omega

def signs (L : Finset (Triple A)) : Finset (Clause A) :=
  L.sigma (fun _ => univ : (t : Triple A) → Finset (↥t.val → Bool))

theorem signs_size (L : Finset (Triple A)) : #(signs L) = 8 * #L := by
  simp only [signs, card_sigma, card_univ, eight, sum_const, smul_eq_mul, mul_comm]

theorem obstruction (L : Finset (Triple A)) (U : Space (Clause A))
    (small : U ≤ van (signs L)ᶜ) {x : Clause A → K} (one : singleton x U) :
    dim U ≤ #L := by
  have orig : accepts x := by
    simpa using (one 0 U.zero_mem).mpr rfl
  obtain ⟨y, hy⟩ := orig
  have e : U ⊓ van (L.image (signAt y)) = ⊥ := by
    apply eq_bot_iff.mpr
    intro u hu
    rw [Submodule.mem_bot]
    refine (one u hu.1).mp ⟨y, ?_⟩
    rintro i hi
    have at0 : u i = 0 := by
      obtain ⟨s, _, rfl⟩ := mem_image.mp hi
      by_cases h : s ∈ L
      · exact hu.2 _ (mem_image.mpr ⟨s,h,rfl⟩)
      · exact (small hu.1) _ (by simp [signs, signAt, h])
    simp [at0, hy i hi]
  have r := seen_le U (L.image (signAt y))
  rw [seen, e, dim_bot, Nat.sub_zero] at r
  exact r.trans card_image_le

theorem sharp (A : Type) [Fintype A] [DecidableEq A] (q : ℕ)
    (hq : q ≤ Fintype.card (Clause A)) :
    ∃ W : Space (Clause A), dim W = q ∧
      ∀ U ≤ W, ∀ x, singleton x U → dim U ≤ (q + 7) / 8 := by
  rw [label_count] at hq
  have size : (q + 7) / 8 ≤ #(univ : Finset (Triple A)) := by
    rw [card_univ, Fintype.card_coe, card_powersetCard, card_univ]
    omega
  obtain ⟨L, _, card⟩ := exists_subset_card_eq size
  have need : q ≤ dim (van (signs L)ᶜ) :=
    le_trans (by rw [signs_size, card]; omega) (dimension_floor _)
  obtain ⟨W, le, dw⟩ := trim _ need
  refine ⟨W, dw, ?_⟩
  intro U uw x one
  exact (obstruction L U (uw.trans le) one).trans_eq card

#print axioms lower
#print axioms sharp

end
end PermissionSection
