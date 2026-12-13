/-!
The exterior of a four-edge cut permits no singleton color type, by the
two-color path argument in the companion note. Each pair of distinct
types occurs as the entire support of one of six elementary caps. Here
we isolate exactly what those two combinatorial facts buy for decision.
-/
namespace FourPortColorDecisions

variable {α : Type}  -- For the application, the four palette orbits.

def compatible (S E : α → Prop) : Prop := ∃ x, S x ∧ E x
def movable (E : α → Prop) : Prop := ∀ x, E x → ∃ y, E y ∧ x ≠ y
def sameTests (S R : α → Prop) : Prop :=
  ∀ x y, x ≠ y → ((S x ∨ S y) ↔ (R x ∨ R y))

theorem replace_one {S R E : α → Prop} (h : sameTests S R) (move : movable E)
    (ok : compatible S E) : compatible R E := by
  obtain ⟨x, sx, ex⟩ := ok
  obtain ⟨y, ey, ne⟩ := move x ex
  rcases (h x y ne).mp (Or.inl sx) with rx | ry
  · exact ⟨x, rx, ex⟩
  · exact ⟨y, ry, ey⟩

theorem cap_criterion (S R : α → Prop) :
    sameTests S R ↔ ∀ E, movable E → (compatible S E ↔ compatible R E) := by
  constructor
  · intro h E move
    exact ⟨replace_one h move, replace_one (fun x y ne => (h x y ne).symm) move⟩
  · intro h x y ne
    let E := fun z => z = x ∨ z = y
    have move : movable E := by
      intro z hz
      rcases hz with rfl | rfl
      · exact ⟨y, Or.inr rfl, ne⟩
      · exact ⟨x, Or.inl rfl, ne.symm⟩
    have pair (T : α → Prop) : compatible T E ↔ (T x ∨ T y) := by
      constructor
      · rintro ⟨z, tz, rfl | rfl⟩
        · exact Or.inl tz
        · exact Or.inr tz
      · rintro (tx | ty)
        · exact ⟨x, tx, Or.inl rfl⟩
        · exact ⟨y, ty, Or.inr rfl⟩
    exact (pair S).symm.trans ((h E move).trans (pair R))

theorem free_vertex {S E : α → Prop}
    (caps : ∀ x y, x ≠ y → S x ∨ S y) (move : movable E) :
    compatible S E ↔ ∃ x, E x := by
  constructor
  · rintro ⟨x, _, ex⟩
    exact ⟨x, ex⟩
  · rintro ⟨x, ex⟩
    obtain ⟨y, ey, ne⟩ := move x ex
    rcases caps x y ne with sx | sy
    · exact ⟨x, sx, ex⟩
    · exact ⟨y, sy, ey⟩

#print axioms cap_criterion
#print axioms free_vertex
end FourPortColorDecisions
