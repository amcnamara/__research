import Std

/-! The weight of a new maximal element includes all newly reached sites of
    the ideal. The direction on incomparable pairs supplies a short test. -/
namespace WeightedPrismIdeals

variable {α : Type} {P Q : α → α → Prop}

/-- P is the reflexive order of sites. Q strictly orients each incomparable pair. -/
structure DualDirections (P Q : α → α → Prop) : Prop where
  pt : ∀ {x y z}, P x y → P y z → P x z
  qt : ∀ {x y z}, Q x y → Q y z → Q x z
  cross : ∀ {x y}, Q x y → ¬ P x y ∧ ¬ P y x
  orient : ∀ x y, P x y ∨ P y x ∨ Q x y ∨ Q y x

/-- A site lying below two maxima must lie below every intervening maximum. -/
theorem interval (d : DualDirections P Q) {x y z w : α}
    (xy : Q x y) (yz : Q y z) (wx : P w x) (wz : P w z) : P w y := by
  rcases d.orient w y with wy | yw | h | h
  · exact wy
  · exact False.elim ((d.cross xy).2 (d.pt yw wx))
  · exact False.elim ((d.cross (d.qt h yz)).1 wz)
  · exact False.elim ((d.cross (d.qt xy h)).2 wx)

/-- Maximum y was last before z in the chain. Given that w is now covered,
    testing every prior maximum and testing y alone give the same charge. -/
theorem fresh (d : DualDirections P Q) {y z w : α} (previous : α → Prop)
    (present : previous y) (last : ∀ x, previous x → x = y ∨ Q x y)
    (yz : Q y z) (wz : P w z) :
    (¬ ∃ x, previous x ∧ P w x) ↔ ¬ P w y := by
  constructor
  · exact fun old wy => old ⟨y, present, wy⟩
  · rintro wy ⟨x, hx, wx⟩
    rcases last x hx with rfl | xy
    · exact wy wx
    · exact wy (interval d xy yz wx wz)

/-- A three-key forbidden corner becomes a directed implication in either
    orientation iff the two site gauges obey this one XOR equation. -/
theorem gauge (a b x y : Bool) :
    ((a ^^ x) != (b ^^ y)) = true ↔ (x ^^ y) = !(a ^^ b) := by
  cases a <;> cases b <;> cases x <;> cases y <;> decide

#print axioms interval
#print axioms fresh
#print axioms gauge
end WeightedPrismIdeals
