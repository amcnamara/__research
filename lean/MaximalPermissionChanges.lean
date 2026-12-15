import CompactFusionMasks

namespace CompactFusion.Permissions

variable {Z : Type*}

def changed (f E : Z → Prop) (x : Z) : Prop := f x ∨ E x

/-- A restriction to maximal negatives permits independent changes, even
when every new positive must be closed upward under further releases. -/
theorem upward [PartialOrder Z] (f E : Z → Prop)
    (inc : ∀ x y, x ≤ y → f x → f y)
    (top : ∀ x, E x → ∀ y, x < y → f y) :
    ∀ x y, x ≤ y → changed f E x → changed f E y := by
  rintro x y h (a | a)
  · exact Or.inl (inc x y h a)
  · rcases eq_or_lt_of_le h with e | l
    · exact Or.inr (e ▸ a)
    · exact Or.inl (top x a y l)

theorem changed_exactly (f E : Z → Prop) (negative : ∀ z, E z → ¬ f z) (x : Z) :
    (changed f E x ∧ ¬ f x) ↔ E x := by
  constructor
  · rintro ⟨h,n⟩
    exact h.resolve_left n
  · exact fun h => ⟨Or.inr h, negative x h⟩

/-- Two opposite compulsory clauses rule out every exceptional word while
leaving at least one honest extension of any satisfying assignment. -/
theorem two_queries (f E : Z → Prop) (left right : Z → Z)
    (split : ∀ z, f z ↔ f (left z) ∨ f (right z))
    (outside : ∀ z, ¬ E (left z) ∧ ¬ E (right z)) (x : Z) :
    f x ↔ changed f E (left x) ∨ changed f E (right x) := by
  obtain ⟨l,r⟩ := outside x
  rw [split x]
  simp only [changed,l,r,or_false]

variable {R C I J : Type*}

/-- Two samples at a marked cell. Negatives of the first keep its row,
those of the second keep its column. -/
structure Samples (z : R → C → J → Bool) (i : R) (j : C) where
  cols : C → Prop
  rows : R → Prop
  outCol : ∀ b, cols b → z i b ≠ z i j
  outRow : ∀ a, rows a → z a j ≠ z i j
  both : ∀ k, (∃ b, cols b ∧ z i b k = z i j k) ∧
               (∃ a, rows a ∧ z a j k = z i j k)
  nonempty : ∃ b, cols b

variable {z : R → C → J → Bool} {i : R} {j : C} (S : Samples z i j)

def witnesses : Witness (J → Bool) where
  x := z i j
  neg y := (∃ b, S.cols b ∧ z i b = y) ∨ (∃ a, S.rows a ∧ z a j = y)
  excludes := by
    rintro (⟨b,h,e⟩ | ⟨a,h,e⟩)
    · exact S.outCol b h e
    · exact S.outRow a h e
  accepts g := (∃ b, S.cols b ∧ g (z i b)) ∧ (∃ a, S.rows a ∧ g (z a j))
  empty := by
    rintro ⟨⟨_,_,e⟩,_⟩
    exact e
  up := by
    rintro p q le ⟨⟨b,hb,pb⟩,⟨a,ha,pa⟩⟩
    exact ⟨⟨b,hb,le _ (Or.inl ⟨b,hb,rfl⟩) pb⟩,
           ⟨a,ha,le _ (Or.inr ⟨a,ha,rfl⟩) pa⟩⟩

/-- Every permission on the grid comes entirely from one of the two axes. -/
def single_axis (z : R → C → J → Bool) :=
  ∀ k i j, (∀ b, z i b k = z i j k) ∨ (∀ a, z a j k = z i j k)

theorem signed (axis : single_axis z) (k : J) (v : Bool) :
    (witnesses S).accepts (fun y => y k = v) ↔ z i j k = v := by
  constructor
  · rintro ⟨⟨b,_,p⟩,⟨a,_,q⟩⟩
    rcases axis k i j with e | e
    · exact (e b).symm.trans p
    · exact (e a).symm.trans q
  · rintro rfl
    exact S.both k

theorem missed_axis (D : DAG I (J → Bool)) {g : I}
    (active : D.val g (z i j)) (lost : Loss D (witnesses S) g) :
    (D.val g (z i j) ∧ ∀ b, S.cols b → ¬ D.val g (z i b)) ∨
    (D.val g (z i j) ∧ ∀ a, S.rows a → ¬ D.val g (z a j)) := by
  obtain ⟨_,_,_,_,_,h⟩ := lost
  by_cases good : ∃ b, S.cols b ∧ D.val g (z i b)
  · exact Or.inr ⟨active, fun a u w => h ⟨good,a,u,w⟩⟩
  · exact Or.inl ⟨active, fun b u w => good ⟨b,u,w⟩⟩

#print axioms upward
#print axioms changed_exactly
#print axioms two_queries
#print axioms signed
#print axioms missed_axis

end CompactFusion.Permissions
