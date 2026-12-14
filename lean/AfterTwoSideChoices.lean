import Std

namespace AfterTwoSideChoices
variable {A B : Type}

theorem split (l : List A) (p : A → Bool) :
    (l.filter p).length + (l.filter fun a => !(p a)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases e : p a <;> simp [e] <;> omega

def adjacent (E : A → B → Bool) (U : List A) (y : B) :=
  U.any fun a => E a y

/-- The Hall inequality after the external port has been picked and
arbitrary disjoint prescribed internal edges have been removed. -/
theorem hall (E : A → B → Bool) (L : List A) (R : List B)
    (balanced : L.length = R.length) (large : 4 ≤ L.length)
    (left : ∀ x ∈ L, (R.filter fun y => !(E x y)).length ≤ 2)
    (right : ∀ y ∈ R, (L.filter fun x => !(E x y)).length ≤ 2)
    (U : List A) (sub : U.Sublist L) :
    U.length ≤ (R.filter (adjacent E U)).length := by
  by_cases e : 0 < U.length
  · obtain ⟨a, ha⟩ := List.length_pos_iff_exists_mem.mp e
    let M := R.filter fun y => !(adjacent E U y)
    have bound : M.length ≤ 2 := by
      have eq : M.filter (fun y => !(E a y)) = M := by
        apply List.filter_eq_self.mpr
        intro y hy
        have h := (List.mem_filter.mp hy).2
        cases hxy : E a y with
        | false => rfl
        | true =>
          have hyes : adjacent E U y = true := List.any_eq_true.mpr ⟨a, ha, hxy⟩
          simp [hyes] at h
      have incl : M.Sublist R := List.filter_sublist
      have b := (incl.filter (fun y => !(E a y))).length_le
      rw [eq] at b
      exact Nat.le_trans b (left a (sub.subset ha))
    have total : (R.filter (adjacent E U)).length + M.length = R.length :=
      split R (adjacent E U)
    by_cases t : 0 < M.length
    · obtain ⟨y, hy⟩ := List.length_pos_iff_exists_mem.mp t
      obtain ⟨hR,hno⟩ := List.mem_filter.mp hy
      have eq : U.filter (fun x => !(E x y)) = U := by
        apply List.filter_eq_self.mpr
        intro x hx
        cases hxy : E x y with
        | false => rfl
        | true =>
          have hyes : adjacent E U y = true := List.any_eq_true.mpr ⟨x,hx,hxy⟩
          simp [hyes] at hno
      have b := (sub.filter (fun x => !(E x y))).length_le
      rw [eq] at b
      have := Nat.le_trans b (right y hR)
      omega
    · have := sub.length_le
      omega
  · omega

theorem afterRemoval (E : A → B → Bool) (L : List A) (R : List B)
    (left : ∀ x ∈ L, (R.filter fun y => !(E x y)).length ≤ 2)
    (right : ∀ y ∈ R, (L.filter fun x => !(E x y)).length ≤ 2)
    (I : List A) (J : List B) (i : I.Sublist L) (j : J.Sublist R)
    (bal : I.length = J.length) (large : 4 ≤ I.length)
    (U : List A) (sub : U.Sublist I) :
    U.length ≤ (J.filter (adjacent E U)).length :=
  hall E I J bal large
    (fun x hx => Nat.le_trans (j.filter _).length_le (left x (i.subset hx)))
    (fun y hy => Nat.le_trans (i.filter _).length_le (right y (j.subset hy))) U sub

#print axioms split
#print axioms hall
#print axioms afterRemoval
end AfterTwoSideChoices
