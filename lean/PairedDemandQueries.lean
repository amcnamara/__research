import Std

namespace PairedDemandQueries

/- A vertex represents all copies of the same hit. Different rows are
   joined by a single matching of extra forbidden pairs. -/
structure Graph (A B : Type) where
  row : A → B
  mate : A → A
  other : ∀ v, row (mate v) ≠ row v
  back : ∀ v, mate (mate v) = v

variable {A B : Type} (g : Graph A B)

def closed (x y : A) : Prop := g.row y = g.row x ∨ y = g.mate x

theorem alone (x : A) : ∃ y, closed g x y ∧ g.row y ≠ g.row x :=
  ⟨g.mate x, Or.inr rfl, g.other x⟩

theorem same (x y z : A) (h : x ≠ y) (e : g.row x = g.row y) :
    closed g x z ∧ closed g y z ↔ g.row z = g.row x := by
  constructor
  · rintro ⟨a | a, b | b⟩
    · exact a
    · exact a
    · exact b.trans e.symm
    · have clash := congrArg g.mate (a.symm.trans b)
      rw [g.back, g.back] at clash
      exact (h clash).elim
  · exact fun f => ⟨Or.inl f, Or.inl (f.trans e)⟩

theorem different (x y z : A) (h : closed g x y) (e : g.row x ≠ g.row y) :
    closed g x z ∧ closed g y z ↔ z = x ∨ z = y := by
  have m : y = g.mate x := h.resolve_left (Ne.symm e)
  have n : g.mate y = x := by rw [m, g.back]
  constructor
  · rintro ⟨a | a, b | b⟩
    · exact (e (a.symm.trans b)).elim
    · exact Or.inl (b.trans n)
    · exact Or.inr (a.trans m.symm)
    · exact Or.inr (a.trans m.symm)
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, Or.inr n.symm⟩
    · exact ⟨Or.inr m, Or.inl rfl⟩

/-- One signed query over all groups reveals the exact number j of
    flipped ordinary groups relative to the root. The first hit index
    is m for no hit. -/
def index (m j : Nat) : Nat :=
  if 2*j ≤ m then m - 2*j else 2*j - m - 1

theorem first (m j : Nat) :
    (max (15*m - 30*j) (30*j - 15*m - 13)) / 15 = index m j := by
  unfold index
  split <;> omega

theorem unique (m a b : Nat) (sameIndex : index m a = index m b) :
    a = b := by
  unfold index at sameIndex
  split at sameIndex <;> split at sameIndex <;> omega

#print axioms alone
#print axioms same
#print axioms different
#print axioms first
#print axioms unique
end PairedDemandQueries
