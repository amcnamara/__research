import SupportingOriginalPermissionNames

/-! At exact rank, either the one-YES section can be enlarged by one
dimension, or the direction space varies just a balanced coordinate set.
In particular no mixed kernel avoids the enlarged section. -/

open Finset Module
namespace PermissionSection
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

theorem distinguish (i j : Clause A) (ne : i ≠ j) :
    ∃ y, i ∈ required y ∧ j ∉ required y := by
  obtain ⟨s,p⟩ := i
  obtain ⟨t,q⟩ := j
  let y (a : A) := if h : a ∈ s.val then p ⟨a,h⟩ else
    if g : a ∈ t.val then !q ⟨a,g⟩ else false
  refine ⟨y, (belongs y s p).mpr (fun i => by simp [y,i.property]), ?_⟩
  intro h
  have v := (belongs y t q).mp h
  have ts : t.val ⊆ s.val := by
    intro a atT
    by_contra off
    have w := v ⟨a,atT⟩
    simp [y,off,atT] at w
  have same : t = s := Subtype.ext (eq_of_subset_of_card_le ts (by rw [three, three]))
  subst t
  apply ne
  exact congrArg (Sigma.mk s) (funext fun i => by simpa [y,i.property] using v i)

theorem split_space (W : Space I) (S : Finset I)
    (eq : seen W S + seen W Sᶜ = dim W) :
    W ⊓ van S ⊔ W ⊓ van Sᶜ = W := by
  apply Submodule.eq_of_le_of_finrank_le (sup_le inf_le_left inf_le_left)
  change dim W ≤ dim _
  have total : dim (W ⊓ van S ⊔ W ⊓ van Sᶜ) + dim ((W ⊓ van S) ⊓ (W ⊓ van Sᶜ)) =
      dim (W ⊓ van S) + dim (W ⊓ van Sᶜ) :=
    Submodule.finrank_sup_add_finrank_inf_eq _ _
  rw [← inf_inf_distrib_left, ← van_union, union_compl, van_univ, inf_bot_eq, dim_bot] at total
  have := seen_add W S
  have := seen_add W Sᶜ
  omega

theorem erase_others (W : Space (Clause A))
    (split : ∀ y, seen W (required y) + seen W (required y)ᶜ = dim W)
    (u : Clause A → K) (hu : u ∈ W) (i : Clause A) (L : Finset (Clause A)) (off : i ∉ L) :
    ∃ v ∈ W ⊓ van L, v i = u i := by
  induction L using Finset.induction_on with
  | empty => exact ⟨u, ⟨hu, fun _ hi => False.elim (not_mem_empty _ hi)⟩, rfl⟩
  | @insert j B _ ih =>
    simp only [mem_insert, not_or] at off
    obtain ⟨v, hv, eq⟩ := ih off.2
    obtain ⟨y, iy, jy⟩ := distinguish i j off.1
    have h := hv.1
    rw [← split_space W _ (split y)] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp h
    refine ⟨b, ⟨hb.1, ?_⟩, by simpa [ha.2 i iy] using eq⟩
    intro l hl
    by_cases hy : l ∈ required y
    · have bl : l ∈ B := (mem_insert.mp hl).resolve_left (by rintro rfl; contradiction)
      simpa [ha.2 l hy] using hv.2 l bl
    exact hb.2 _ (mem_compl.mpr hy)

theorem from_splits (W : Space (Clause A))
    (split : ∀ y, seen W (required y) + seen W (required y)ᶜ = dim W) :
    ∃ B, W = van Bᶜ ∧ #B = dim W ∧ ∀ y, #(B ∩ required y) = seen W (required y) := by
  obtain ⟨B, _, ind, sz⟩ := basis W univ
  rw [seen_univ] at sz
  have trivial : W ⊓ van B = ⊥ := by
    apply Eq.symm
    apply Submodule.eq_of_le_of_finrank_le bot_le
    change dim (W ⊓ van B) ≤ dim (⊥ : Space (Clause A))
    have := seen_add W B
    rw [dim_bot]
    omega
  have sub : W ≤ van Bᶜ := by
    intro u hu i hi
    obtain ⟨v, hv, eq⟩ := erase_others W split u hu i B (mem_compl.mp hi)
    rw [trivial, Submodule.mem_bot] at hv
    simp [← eq,hv]
  have sc : seen W Bᶜ = 0 := by simp [seen, inf_eq_left.mpr sub]
  have same := Submodule.eq_of_le_of_finrank_le sub (by
    change dim (van Bᶜ) ≤ dim W
    have h := seen_le (van Bᶜ) B
    rw [seen, inf_comm, ← van_union, union_compl, van_univ, dim_bot] at h
    omega)
  refine ⟨B, same, sz, ?_⟩
  intro y
  have low := seen_indep (show B ∩ required y ⊆ B from inter_subset_left) ind
  have right : required y ⊆ (B ∩ required y) ∪ Bᶜ := by
    intro i hi
    by_cases h : i ∈ B <;> simp [h,hi]
  have a := seen_mono W right
  have b := seen_subadd W (B ∩ required y) Bᶜ
  have c := seen_mono W (show B ∩ required y ⊆ required y from inter_subset_right)
  omega

/-- Outside the balanced coordinate case a section gains a dimension.
The alternative is stated without assumptions about a circuit. -/
theorem boundary {h : ℕ} (hv : 136 ≤ Fintype.card A)
    (W : Space (Clause A)) (dw : dim W = 8 * h) :
    (∃ U ≤ W, dim U = h+1 ∧ ∃ x, singleton x U) ∨
    (∃ B, W = van Bᶜ ∧ #B = 8 * h ∧ ∀ y, #(B ∩ required y) = h) := by
  by_cases bigger : ∃ y, h < seen W (required y) ∧
      5 * dim W + 2 * seen W (required y)ᶜ ≤ 54 * seen W (required y)
  · left
    obtain ⟨y, high, tight⟩ := bigger
    obtain ⟨G, cost, off, hit⟩ := guard_cover y (by omega)
    obtain ⟨U, le, d, x, sec⟩ := section_target W required y hv
      (by simp [Fintype.card_fun]) (separation y) G cost off hit (k := h+1)
      high (by omega)
    refine ⟨U, le, d, x, ?_⟩
    intro u hu
    constructor
    · rintro ⟨z,ok⟩
      exact ((sec u hu z).mp ok).1
    · intro eq
      exact ⟨y, (sec u hu y).mpr ⟨eq, rfl⟩⟩
  right
  have low (y : A → Bool) (i : Clause A) (inside : i ∈ required y) :
      27 * visits (fun z => required (disturb z y)) i = Fintype.card (A → Fin 3) := by
    obtain ⟨s,p⟩ := i
    rw [noisy]
    simp [(belongs y s p).mp inside]
  have mean := rank_mean W required disturb flip_perm uniform_count low off_count
  have full (y) : dim W ≤ seen W (required y) + seen W (required y)ᶜ := by
    have sub := seen_subadd W (required y) (required y)ᶜ
    rwa [union_compl, seen_univ] at sub
  have point (y) (_ : y ∈ univ) :
      54 * seen W (required y) ≤ 5 * dim W + 2 * seen W (required y)ᶜ := by
    by_contra! bad
    have := full y
    exact bigger ⟨y, by omega, bad.le⟩
  have eq := (sum_eq_sum_iff_of_le point).mp (le_antisymm (sum_le_sum point) mean)
  have both (y) : seen W (required y) = h ∧
      seen W (required y) + seen W (required y)ᶜ = dim W := by
    have e := eq y (mem_univ _)
    have := full y
    have small : seen W (required y) ≤ h := Nat.le_of_not_gt fun gt => bigger ⟨y,gt,e.ge⟩
    omega
  obtain ⟨B, coor, size, bal⟩ := from_splits W (fun y => (both y).2)
  exact ⟨B, coor, size.trans dw, fun y => (bal y).trans (both y).1⟩

/-- Failure for every YES forces a full coordinate kernel on balanced signs. -/
theorem forced_coordinates {h t d : ℕ} {N : Type} (hv : 136 ≤ Fintype.card A)
    (W : Space (Clause A)) (dw : dim W = 8 * h) (td : t*d = h)
    (F : N → (Clause A → K) → K) (low : ∀ j, onAnswers W d (F j))
    (failure : ∀ x, accepts x → ∃ J : List N, J.length ≤ t ∧
        ∀ z, J.map (fun j => F j z) = J.map (fun j => F j x) → accepts z) :
    ∃ B, W = van Bᶜ ∧ #B = 8*h ∧ ∀ y, #(B ∩ required y) = h := by
  rcases boundary hv W dw with ⟨U,le,size,x,one⟩ | done
  · have yes : accepts x := by simpa using (one _ U.zero_mem).mpr rfl
    obtain ⟨J,len,sound⟩ := failure x yes
    obtain ⟨u,hu,ne,eq⟩ := repeat_values le (by rw [td,size]) F low x J len
    exact False.elim (ne ((one u hu).mp (sound _ eq)))
  exact done

#print axioms forced_coordinates

end
end PermissionSection
