import SparsePrismWeights

/-! Expose the first check of a five-site group. The support proof takes
single-block weight bounds and a cheap lift of each required orientation. -/

namespace LinkedSyndromeTaps

theorem tap (a b c u v q : Bool) :
    ((a ^^ u ^^ v) = q ∧ (b ^^ u ^^ v) = false ∧ (c ^^ u ^^ v) = false ∧
      (a ^^ b ^^ c) = false) ↔ (a = false ∧ b = q ∧ c = q ∧ (u ^^ v) = q) := by
  cases q with
  | false =>
    rw [show ((u ^^ v) = false) = (u = v) by cases u <;> cases v <;> decide]
    exact SparsePrismWeights.taps a b c u v
  | true =>
    cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> decide

theorem tied (a b c d : Bool) :
    (a = b ∧ c = d ∧ a = d ∧ c = b) ↔ (a = b ∧ c = d ∧ a = c) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

variable {W : Type} (cost : W → Nat) (mark : W → Bool)
  (block : W → Bool → Bool → Prop) (t : Nat)

/-- The first local argument is the tap. The second is the pad translate.
The two blocks can have unrelated representatives for the mate. -/
def joined (i j pad : Bool) :=
  ∃ x y, block x i pad ∧ block y j false ∧ mark x = mark y ∧ cost x + cost y ≤ 2*t

theorem support (yes : Prop)
    (sound : ∀ x, block x true false → cost x ≤ 2*t → yes)
    (cheap : ∀ q p, q = false ∨ yes →
       ∃ x, block x q p ∧ mark x = false ∧ cost x ≤ t)
    (i j : Bool) :
    (joined cost mark block t i j false ∧ joined cost mark block t i j true) ↔
    ((i = false ∧ j = false) ∨ yes) := by
  constructor
  · rintro ⟨⟨x, y, hx, hy, _, h⟩, _⟩
    cases i <;> cases j
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (sound y hy (by omega))
    · exact Or.inr (sound x hx (by omega))
    · exact Or.inr (sound x hx (by omega))
  · intro ok
    have hx : i = false ∨ yes := ok.imp And.left id
    have hy : j = false ∨ yes := ok.imp And.right id
    have both (p : Bool) : joined cost mark block t i j p := by
      obtain ⟨x, ax, mx, cx⟩ := cheap i p hx
      obtain ⟨y, ay, my, cy⟩ := cheap j false hy
      exact ⟨x, y, ax, ay, mx.trans my.symm, by omega⟩
    exact ⟨both false, both true⟩

theorem distance
    (protectedBit : ∀ x, block x false false → mark x = true → 2*t < cost x)
    (x y : W) (hx : block x false false) (hy : block y false false)
    (same : mark x = mark y) (odd : mark x = true) : 2*(2*t) < cost x + cost y := by
  have lo := protectedBit x hx odd
  have hi := protectedBit y hy (same.symm.trans odd)
  omega

theorem threshold (d e low high : Nat) (error : 8*e < 3*d)
    (p : low ≤ e) (q : 3*d ≤ 4*high + 4*e) : 8*low < 3*d ∧ 3*d < 8*high := by
  omega

#print axioms tap
#print axioms tied
#print axioms support
#print axioms distance
#print axioms threshold

end LinkedSyndromeTaps
