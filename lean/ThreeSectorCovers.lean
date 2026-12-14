import Std

namespace ThreeSectorCovers

/-- Integer form of 14 * sqrt 3 <= 49/2 after Parseval. -/
theorem estimate : 4*14^2*3 < 49^2 := by decide

/-- Each of the two frequency tests leaves more than 1/66 of the block. -/
theorem margin (Q B r Z : Nat) (large : 8192 ≤ Q) (small : 32*r ≤ Q+32)
    (width : 2*B = (Q-1)*Q)
    (mixed : 2*((Q-1)*Q) ≤ 60*Z + 49*((Q-1)*r)) :
    B < 66*Z := by
  have step := Nat.mul_le_mul_left (Q-1) small
  have slack := Nat.mul_le_mul_left (Q-1) large
  rw [Nat.mul_add, Nat.mul_left_comm _ 32 r,Nat.mul_comm _ 32] at step
  rw [Nat.mul_comm _ 8192] at slack
  omega

theorem enough (holes B W : Nat) (many : B < 66*holes)
    (space : 100*W ≤ B) : W < holes := by omega

/-- For any original affine case, any large nonempty pair of added messages
is excluded before reading a single free coordinate. -/
theorem outside {I : Type} (nonzero : Prop) (cover : I → Prop) (reserve : I → Prop)
    (count : nonzero → ∃ i, ¬ reserve i ∧ ¬ cover i)
    (pass : ∀ i, ¬ reserve i → cover i) : ¬ nonzero := by
  intro h
  obtain ⟨i,hi,bad⟩ := count h
  exact bad (pass i hi)

inductive Tag where
  | data
  | left
  | right

/-- After removing all message directions each unreserved sector tests
one of three conditions on the old pair and the two scalars. -/
theorem unaltered {I : Type} (tag : I → Tag) (used : I → Prop)
    (all : ∀ s, ∃ i, ¬ used i ∧ tag i = s) (x y a b : Prop) :
    (∀ i, ¬ used i → match tag i with
      | .data => x ∨ y
      | .left => a
      | .right => b) ↔ (x ∨ y) ∧ a ∧ b := by
  constructor
  · intro h
    obtain ⟨i,hi,li⟩ := all .data
    obtain ⟨j,hj,lj⟩ := all .left
    obtain ⟨k,hk,lk⟩ := all .right
    exact ⟨by simpa [li] using h i hi, by simpa [lj] using h j hj,
           by simpa [lk] using h k hk⟩
  · rintro ⟨data,left,right⟩ i _
    cases tag i <;> first | exact data | exact left | exact right

/-- Exact multiplicity of the mixed-radix codebook, including the extra
unilateral digits when the two old ranks differ. -/
def book : List Nat → List (List Nat)
  | [] => [[]]
  | n :: ns => (List.range n).flatMap fun x => (book ns).map (List.cons x)

def size : List Nat → Nat
  | [] => 1
  | n :: ns => n * size ns

theorem bookSize (radices : List Nat) : (book radices).length = size radices := by
  induction radices with
  | nil => rfl
  | cons n ns ih =>
    have count : ∀ l : List Nat,
        (l.flatMap fun x => (book ns).map (List.cons x)).length = l.length*size ns := by
      intro l
      induction l with
      | nil => simp
      | cons a b ib => simp [ib,ih,Nat.add_mul,Nat.add_comm]
    rw [book, count,List.length_range,size]

#print axioms estimate
#print axioms margin
#print axioms enough
#print axioms outside
#print axioms unaltered
#print axioms bookSize
end ThreeSectorCovers
