import Init

/- Four points suffice to contradict surjectivity of one affine cell
   to the joint queries, without assuming that the original two
   directions belong to this cell. -/
namespace TranslatingAHiddenParallelogram

variable {I : Type}
abbrev Point (I : Type) := I → Bool

def shift (x u : Point I) : Point I := fun i => x i ^^ u i
def third (a b c : Point I) : Point I := shift (shift a b) c
def sum4 (a b c d : Bool) : Bool := (a ^^ b) ^^ (c ^^ d)

theorem jump (a b c d A B C D : Bool) :
    sum4 (a ^^ A) (b ^^ B) (c ^^ C) (d ^^ D) =
      (sum4 a b c d ^^ sum4 A B C D) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases A <;> cases B <;> cases C <;> cases D <;> rfl

theorem exchange (a b c x y z : Point I) :
    third (shift a x) (shift b y) (shift c z) =
      shift (third a b c) (third x y z) := by
  funext i
  dsimp only [third, shift]
  cases a i <;> cases b i <;> cases c i <;>
    cases x i <;> cases y i <;> cases z i <;> rfl

/-- K is the joint kernel. The three extra queries force all four
    derivatives to agree with D on K, where D preserves triple sums.
    The three displacements are independent choices of lifts. -/
theorem misses (f : Point I → Bool) (S : Point I → Prop)
    (a b c : Point I) (D : Point I → Bool) (K : Point I → Prop)
    (closed : ∀ x y z, K x → K y → K z → K (third x y z))
    (linear : ∀ x y z, D (third x y z) = (D x ^^ D y ^^ D z))
    (ka : ∀ x, K x → f (shift a x) = (f a ^^ D x))
    (kb : ∀ y, K y → f (shift b y) = (f b ^^ D y))
    (kc : ∀ z, K z → f (shift c z) = (f c ^^ D z))
    (kd : ∀ w, K w → f (shift (third a b c) w) = (f (third a b c) ^^ D w))
    (witness : sum4 (f a) (f b) (f c) (f (third a b c)) = true)
    (affine : ∀ i j k, S i → S j → S k →
      sum4 (f i) (f j) (f k) (f (third i j k)) = false)
    (onto : ∀ u, ∃ x, K x ∧ S (shift u x)) :
    False := by
  obtain ⟨x, hx, sx⟩ := onto a
  obtain ⟨y, hy, sy⟩ := onto b
  obtain ⟨z, hz, sz⟩ := onto c
  have h := affine _ _ _ sx sy sz
  rw [exchange, ka x hx, kb y hy, kc z hz, kd _ (closed _ _ _ hx hy hz),
      jump, witness, linear] at h
  have e : ∀ l m n : Bool, sum4 l m n (l ^^ m ^^ n) = false := by
    intro l m n; cases l <;> cases m <;> cases n <;> rfl
  rw [e] at h
  contradiction

#print axioms jump
#print axioms misses
end TranslatingAHiddenParallelogram
