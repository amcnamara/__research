import SupportingOriginalPermissionNames

/-! At the rank boundary a joint list can kill every NO while its product
has the degree of a minimal accepted set. The factors still have their
individual degree constraints. This restricts which pairs one list covers. -/

open Finset LightSections
namespace PermissionSection
noncomputable section
variable {I N : Type} [DecidableEq I] {d h t : ℕ} {P Q : Finset I → K}

theorem agree_low (p : Low d P) (q : Low d Q)
    (agree : ∀ S, #S ≤ d → P S = Q S) : P = Q := by
  have self : ∀ a : K, a + a = 0 := by decide
  have v := (p.plus q).onBall (fun S le => by rw [agree S le]; apply self)
  funext S
  exact add_right_cancel ((v S).trans (self _).symm)

theorem on_face (p : Low d P) (A B : Finset I) :
    Low d (fun S => P (A ∪ S ∩ B)) := by
  induction p with
  | plus _ _ a b => exact .plus a b
  | term T w bound =>
    by_cases pass : T ⊆ A ∪ B
    · convert Low.term (T \ A) w ((card_le_card sdiff_subset).trans bound) using 1
      funext S
      apply if_congr _ rfl rfl
      constructor
      · intro ok i hi
        obtain ⟨it,ia⟩ := mem_sdiff.mp hi
        exact (mem_inter.mp ((mem_union.mp (ok it)).resolve_left ia)).1
      intro ok i hi
      by_cases ia : i ∈ A
      · exact mem_union.mpr (.inl ia)
      exact mem_union.mpr (.inr (mem_inter.mpr
        ⟨ok (mem_sdiff.mpr ⟨hi,ia⟩), (mem_union.mp (pass hi)).resolve_left ia⟩))
    · convert Low.constant (A := I) d (0 : K) using 1
      funext S
      apply if_neg
      intro h
      exact pass (h.trans (union_subset_union (Subset.refl _) inter_subset_right))

theorem face_terms (J L : Finset I) (a : #J = h) (b : #L = h) (ne : J ≠ L)
    (p : Low h P) (one : P J = 1) (two : P L = 1)
    (sound : ∀ S ⊆ J ∪ L, ¬ J ⊆ S → ¬ L ⊆ S → P S = 0)
    (S : Finset I) (sub : S ⊆ J ∪ L) :
    P S = (if J ⊆ S then 1 else 0) + (if L ⊆ S then 1 else 0) := by
  have q := (Low.term J (1 : K) a.le).plus (Low.term L (1 : K) b.le)
  have same : ∀ R : Finset I, #R ≤ h → R ⊆ J ∪ L →
      P R = (if J ⊆ R then 1 else 0) + (if L ⊆ R then 1 else 0) := by
    intro R size inside
    by_cases f : J ⊆ R
    · have r := eq_of_subset_of_card_le f (by omega)
      have g : ¬ L ⊆ R := fun l => ne (r.trans (eq_of_subset_of_card_le l (by omega)).symm)
      rw [if_pos f, if_neg g, add_zero, ← r, one]
    by_cases g : L ⊆ R
    · rw [if_neg f, if_pos g, zero_add, ← eq_of_subset_of_card_le g (by omega), two]
    rw [if_neg f, if_neg g, zero_add, sound R inside f g]
  have eq := agree_low (on_face p ∅ (J ∪ L)) (on_face q ∅ (J ∪ L))
    (fun R le => same _ (by rw [empty_union]; exact (card_le_card inter_subset_left).trans le)
      (by rw [empty_union]; exact inter_subset_right))
  simpa only [empty_union, inter_eq_left.mpr sub] using congrFun eq S

/-- One fixed list cannot certify both minimal words in the absence
of a third minimal word in their union. -/
theorem cannot_share (F : N → Finset I → K) (names : List N)
    (degree : ∀ i, Low d (F i)) (budget : names.length * d ≤ h)
    (J L : Finset I) (a : #J = h) (b : #L = h) (far : d < #(L \ J))
    (one : ∀ i ∈ names, F i J = 1) (two : ∀ i ∈ names, F i L = 1)
    (sound : ∀ S ⊆ J ∪ L, (∀ i ∈ names, F i S = 1) → J ⊆ S ∨ L ⊆ S) : False := by
  let allTrue (l : List K) : K := if ∀ v ∈ l, v = 1 then 1 else 0
  let P (S) := allTrue (names.map (fun j => F j S))
  have formula (S) : P S = if ∀ j ∈ names, F j S = 1 then 1 else 0 := by
    simp [P, allTrue]
  have p : Low h P := (Low.table F degree names allTrue).raise budget
  have ne : J ≠ L := by rintro rfl; simp at far
  have term := face_terms J L a b ne p ((formula _).trans (if_pos one))
      ((formula _).trans (if_pos two))
      (fun S sub missJ missL => (formula _).trans
        (if_neg (fun eq => (sound S sub eq).elim missJ missL)))
  have whole : ∀ i ∈ names, F i (J ∪ L) = 1 := by
    intro i hi
    have fit : ∀ S : Finset I, #S ≤ d → F i (J ∪ S ∩ L) = 1 := by
      intro S small
      have m : ¬ L ⊆ J ∪ S ∩ L := by
        intro bad
        have l : L \ J ⊆ S := by
          intro j hj
          obtain ⟨jl,jj⟩ := mem_sdiff.mp hj
          exact (mem_inter.mp ((mem_union.mp (bad jl)).resolve_left jj)).1
        exact Nat.not_lt_of_le ((card_le_card l).trans small) far
      have active := term (J ∪ S ∩ L)
        (union_subset_union (Subset.refl _) inter_subset_right)
      rw [formula, if_pos subset_union_left, if_neg m, add_zero] at active
      by_cases all : ∀ j ∈ names, F j (J ∪ S ∩ L) = 1
      · exact all _ hi
      · rw [if_neg all] at active
        exact absurd active zero_ne_one
    have e := agree_low (on_face (degree i) J L) (Low.constant d 1) fit
    simpa using congrFun e L
  have bad := term (J ∪ L) (Subset.refl _)
  rw [formula, if_pos whole, if_pos subset_union_left, if_pos subset_union_right] at bad
  exact absurd bad (by decide)

#print axioms cannot_share

end
end PermissionSection
