import Std

/- A crossing row is recorded once per occurrence. Its inside list is also
   the key shared by occurrences with the same visible disjunction. -/
namespace VisiblePrismEffects

variable {A B : Type}

abbrev Clause (X : Type) := List (X × Bool)
abbrev Word (X : Type) := X → Bool
abbrev Row (A B : Type) := Clause A × Clause B

def hits (x : Word A) (c : Clause A) : Bool :=
  c.any fun t => x t.1 == t.2

def fixed (x : Word A) (pins : Clause A) : Prop :=
  ∀ t ∈ pins, x t.1 = t.2

def meets (x : Word A) (rows : List (Clause A)) : Prop :=
  ∀ c ∈ rows, hits x c = true

def realizes (x : Word A) (rs : List (Row A B)) (pattern : Clause A → Bool) : Prop :=
  ∀ r ∈ rs, hits x r.1 = pattern r.1

def keep (rs : List (Row A B)) (pattern : Clause A → Bool) : List (Clause B) :=
  (rs.filter fun r => !(pattern r.1)).map Prod.snd

def joins (x : Word A) (y : Word B) (rs : List (Row A B)) : Prop :=
  ∀ r ∈ rs, hits x r.1 = true ∨ hits y r.2 = true

/-- In a false effect every internal literal has to be negated. -/
theorem allNegative (x : Word A) (c : Clause A) :
    hits x c = false ↔ ∀ t ∈ c, x t.1 ≠ t.2 := by
  simp [hits]

theorem uniqueKey {x : Word A} {rs : List (Row A B)} {p q : Clause A → Bool}
    (hp : realizes x rs p) (hq : realizes x rs q) :
    ∀ r ∈ rs, p r.1 = q r.1 := fun r h => (hp r h).symm.trans (hq r h)

/-- The same inside effect may be used at many outside rows. -/
theorem splice {x : Word A} {rs : List (Row A B)} {p : Clause A → Bool}
    (h : realizes x rs p) (y : Word B) :
    joins x y rs ↔ meets y (keep rs p) := by
  constructor
  · intro hj c hc
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    obtain ⟨hmem,hneg⟩ := List.mem_filter.mp hr
    rcases hj r hmem with ha|hb
    · rw [h r hmem] at ha
      simp [ha] at hneg
    · exact hb
  · intro hkeep r hr
    rw [h r hr]
    cases e : p r.1 with
    | true => exact Or.inl rfl
    | false =>
      exact Or.inr (hkeep r.2 (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,by simp [e]⟩,rfl⟩))

/-- All primary pins precede the existential choices. No representative
    of a nonempty pattern is fixed in advance. -/
theorem pinned (left : List (Clause A)) (right : List (Clause B))
    (cross : List (Row A B)) (pa : Clause A) (pb : Clause B) :
    (∃ x y, fixed x pa ∧ meets x left ∧ fixed y pb ∧ meets y right ∧ joins x y cross) ↔
    ∃ p, (∃ x, fixed x pa ∧ meets x left ∧ realizes x cross p) ∧
      (∃ y, fixed y pb ∧ meets y right ∧ meets y (keep cross p)) := by
  constructor
  · rintro ⟨x,y,hx,hl,hy,hr,hc⟩
    have hx' : realizes x cross (hits x) := fun _ _ => rfl
    exact ⟨hits x,⟨x,hx,hl,hx'⟩,y,hy,hr,(splice hx' y).mp hc⟩
  · rintro ⟨p,⟨x,hx,hl,he⟩,y,hy,hr,hk⟩
    exact ⟨x,y,hx,hl,hy,hr,(splice he y).mpr hk⟩

#print axioms allNegative
#print axioms uniqueKey
#print axioms splice
#print axioms pinned

end VisiblePrismEffects
