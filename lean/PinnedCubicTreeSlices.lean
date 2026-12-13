import Std.Tactic

/-!
One leaf can represent many surviving copies of one affine term.
The geometric input concerns the actual ranks on the two sides of each cut.
-/

namespace PinnedCubicTreeSlices

variable {α : Type}

inductive Tree (α : Type) where
  | leaf (label : α)
  | join (left right : Tree α)

def Tree.mass (w : α → Nat) : Tree α → Nat
  | .leaf x => w x
  | .join l r => l.mass w + r.mass w

def Tree.pieces : Tree α → List (Tree α)
  | .leaf x => [.leaf x]
  | .join l r => .join l r :: (l.pieces ++ r.pieces)

/-- A child subtree with between one and two thirds of the marked mass.
    At the top the total is the mass of the entire rooted tree. -/
theorem balanced (w : α → Nat) (total : Nat) (t : Tree α)
    (atoms : ∀ x, 3*w x ≤ 2*total) (large : total ≤ 3*t.mass w) :
    ∃ piece ∈ t.pieces, total ≤ 3*piece.mass w ∧ 3*piece.mass w ≤ 2*total := by
  induction t with
  | leaf x => exact ⟨.leaf x, by simp [Tree.pieces], large, atoms x⟩
  | join l r il ir =>
    by_cases h : 3*(Tree.join l r).mass w ≤ 2*total
    · exact ⟨.join l r, by simp [Tree.pieces], large, h⟩
    simp only [Tree.mass] at h
    by_cases hl : total ≤ 3*l.mass w
    · obtain ⟨a, ha, h1, h2⟩ := il hl
      exact ⟨a, by simp [Tree.pieces, ha], h1, h2⟩
    obtain ⟨a, ha, h1, h2⟩ := ir (by omega)
    exact ⟨a, by simp [Tree.pieces, ha], h1, h2⟩

/-- The two span-loss implications come from scalar bias. The last
    inequality uses that shared information is bounded by edge dimension. -/
theorem thin (w : α → Nat) (t : Tree α) (slice u d width : Nat)
    (span : u ≤ d+2) (small : width+18 < u)
    (atom : ∀ x, 512*w x ≤ 9*slice)
    (cuts : ∀ a ∈ t.pieces, a ≠ t → ∃ left right : Nat,
        (9*slice < 512*a.mass w → d ≤ left+8) ∧
        (9*slice < 512*(t.mass w-a.mass w) → d ≤ right+8) ∧
        left+right ≤ d+width) :
    512*t.mass w ≤ 27*slice := by
  by_cases h : 512*t.mass w ≤ 27*slice
  · exact h
  have cap : ∀ x, 3*w x ≤ 2*t.mass w := by
    intro x
    have := atom x
    omega
  obtain ⟨a, ha, big, little⟩ := balanced w (t.mass w) t cap (by omega)
  have proper : a ≠ t := by
    intro eq
    subst a
    omega
  obtain ⟨l,r,hl,hr,hw⟩ := cuts a ha proper
  have lrank := hl (by omega)
  have rrank := hr (by omega)
  omega

/-- A different cut may be used by each exact support tree or rectangle.
    The common word count and the individual coverage bounds are inputs. -/
theorem cover (counts : List Nat) (words required : Nat) (nonempty : 0 < words)
    (localMass : ∀ n ∈ counts, required * n ≤ words) (all : words ≤ counts.sum) :
    required ≤ counts.length := by
  have cap (xs : List Nat) (h : ∀ n ∈ xs, required*n ≤ words) :
      required*xs.sum ≤ xs.length*words := by
    induction xs with
    | nil => simp
    | cons n tail ih =>
      rw [List.sum_cons, Nat.mul_add, List.length_cons, Nat.add_mul, Nat.one_mul,
        Nat.add_comm (tail.length*words)]
      exact Nat.add_le_add (h n (by simp)) (ih (by intro y hy; exact h y (by simp [hy])))
  exact Nat.le_of_mul_le_mul_right
    (Nat.le_trans (Nat.mul_le_mul_left required all) (cap counts localMass)) nonempty

/-- Three losses for field points and four possible nontrivial sums. -/
theorem exceptional (q root m : Nat) (big : 2048*root ≤ q)
    (degree : m ≤ root) (pos : 3 ≤ root) :
    4096*(6*root + 3 + 3*m) + 4*q ≤ 24*q := by omega

/-- Include every physical site outside the repeated cells. -/
theorem missedPin (kb d active exceptionalRows changes tail cost : Nat)
    (pos : 0 < kb) (pad : 128*d ≤ kb)
    (trees : 512*active ≤ 27*kb) (bad : 512*exceptionalRows ≤ 3*kb)
    (shifts : 512*changes ≤ kb) (extra : 1024*tail ≤ kb)
    (visible : cost ≤ active + exceptionalRows + changes + 8*d + tail) :
    8*cost < kb + 8*d := by omega

#print axioms balanced
#print axioms thin
#print axioms cover
#print axioms exceptional
#print axioms missedPin

end PinnedCubicTreeSlices
