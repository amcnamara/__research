import ShortParityBoundary

/-! Symmetric trilinear forms on binary label masks. A block sum represents
one. The idempotence relation follows by summing over the block of a label
and using symmetry to cancel mixed terms. It is part of Legal below. -/
namespace RejectedCubicProjection
open ShortParity

variable {n : Nat}

structure Rules (n : Nat) where
  one : Mask n
  block : Mask n → Prop
  conflict : Fin n → Fin n → Prop

structure Cubic (n : Nat) where
  p : Mask n → Mask n → Mask n → Bool
  linear : ∀ a b c d, p (sx a b) c d = (p a c d ^^ p b c d)
  sym : ∀ a b c, p a b c = p b a c
  last : ∀ a b c, p a b c = p a c b

theorem zero (T : Cubic n) (s t : Mask n) : T.p emptyMask s t = false := by
  have h := T.linear emptyMask emptyMask s t
  simpa using h

theorem second (T : Cubic n) (a b c d : Mask n) :
    T.p a (sx b c) d = (T.p a b d ^^ T.p a c d) := by
  rw [T.sym, T.linear, T.sym b, T.sym c]

structure Legal (R : Rules n) (T : Cubic n) : Prop where
  mass : T.p R.one R.one R.one = true
  blocks : ∀ g, R.block g → ∀ s t, T.p g s t = T.p R.one s t
  idem : ∀ s t, T.p s s t = T.p R.one s t
  conflicts : ∀ i j, R.conflict i j → ∀ t, T.p (unitMask i) (unitMask j) t = false

def diagonal (T : Cubic n) : Mask n :=
  fun i => T.p (unitMask i) (unitMask i) (unitMask i)

def project (u x s : Mask n) := if dot s u then sx s x else s

theorem distributes (u x a b : Mask n) :
    project u x (sx a b) = sx (project u x a) (project u x b) := by
  funext i
  unfold project
  rw [dot_sx]
  cases dot a u <;> cases dot b u <;> simp [sx] <;>
    cases a i <;> cases b i <;> cases x i <;> rfl

def change (T : Cubic n) (u x : Mask n) : Cubic n where
  p s t r := T.p (project u x s) (project u x t) (project u x r)
  linear := by intros; rw [distributes, T.linear]
  sym := by intros; rw [T.sym]
  last := by intros; rw [T.last]

structure Free (R : Rules n) (T : Cubic n) (u : Mask n) : Prop where
  constant : dot R.one u = false
  balanced : ∀ g, R.block g → dot g u = false
  left : ∀ i j, R.conflict i j → u i = false → u j = true →
    ∀ s t, T.p (unitMask i) s t = false
  right : ∀ i j, R.conflict i j → u i = true → u j = false →
    ∀ s t, T.p (unitMask j) s t = false
  opposite : ∀ i j, R.conflict i j → u i = true → u j = true →
    ∀ s t, (T.p (unitMask i) s t ^^ T.p (unitMask j) s t) = T.p R.one s t

variable {R : Rules n} {T : Cubic n} {u x : Mask n}

theorem preserves (h : Legal R T) (f : Free R T u) (x : Mask n) :
    Legal R (change T u x) := by
  have ht : project u x R.one = R.one := by simp [project, f.constant]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [change, ht] using h.mass
  · intro g hg s t
    have he : project u x g = g := by simp [project, f.balanced g hg]
    simp only [change, he, ht, h.blocks g hg]
  · intro s t
    simp only [change, ht, h.idem]
  · intro i j hij t
    let r := project u x t
    change T.p (project u x (unitMask i)) (project u x (unitMask j)) r = false
    cases hi : u i <;> cases hj : u j
    · simpa [project, hi, hj] using h.conflicts i j hij r
    · simp [project, hi, hj, f.left i j hij hi hj]
    · rw [T.sym]
      simp [project, hi, hj, f.right i j hij hi hj]
    · have ho := f.opposite i j hij hi hj x r
      have l : project u x (unitMask i) = sx (unitMask i) x := by simp [project, hi]
      have m : project u x (unitMask j) = sx (unitMask j) x := by simp [project, hj]
      rw [l, m, T.linear, second, second, h.conflicts i j hij, T.sym x (unitMask j),
          h.idem, ← ho]
      cases T.p (unitMask i) x r <;> cases T.p (unitMask j) x r <;> rfl

def Rejected (R : Rules n) (x : Mask n) : Prop :=
  ¬∃ W, Legal R W ∧ ∀ s t, W.p x s t = false

theorem rejected_even (h : Legal R T) (f : Free R T u) (reject : Rejected R x) :
    dot x u = false := by
  cases e : dot x u
  · rfl
  · exfalso
    apply reject
    refine ⟨change T u x, preserves h f x, ?_⟩
    intro s t
    have hz : project u x x = emptyMask := by simp [project, e]
    simp only [change, hz, zero]

def triple (A B C : Cubic n) : Cubic n where
  p s t r := A.p s t r ^^ B.p s t r ^^ C.p s t r
  linear a b c d := by
    rw [A.linear, B.linear, C.linear]
    cases A.p a c d <;> cases A.p b c d <;> cases B.p a c d <;>
      cases B.p b c d <;> cases C.p a c d <;> cases C.p b c d <;> rfl
  sym a b c := by rw [A.sym, B.sym, C.sym]
  last a b c := by rw [A.last, B.last, C.last]

theorem legal_triple {A B C : Cubic n} (a : Legal R A) (b : Legal R B) (c : Legal R C) :
    Legal R (triple A B C) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [triple, a.mass, b.mass, c.mass]
  · intro g hg s t
    simp only [triple, a.blocks g hg, b.blocks g hg, c.blocks g hg]
  · intro s t
    simp only [triple, a.idem, b.idem, c.idem]
  · intro i j hij t
    simp [triple, a.conflicts i j hij, b.conflicts i j hij, c.conflicts i j hij]

theorem diagonal_total (h : Legal R T) (s : Mask n) :
    T.p s s s = T.p s R.one R.one := by
  rw [h.idem, T.sym, T.last s R.one s, h.idem, T.sym]

theorem switched (h : Legal R T) (f : Free R T u) :
    diagonal (change T u R.one) = sx (diagonal T) u := by
  funext i
  simp only [diagonal, sx]
  rw [diagonal_total (preserves h f R.one), diagonal_total h]
  have ht : project u R.one R.one = R.one := by simp [project, f.constant]
  simp only [change, ht]
  cases v : u i <;> simp [project, v, T.linear, h.mass]

def consistent (R : Rules n) (A : Cubic n) : Prop :=
  Legal R A ∧ ∀ x, Rejected R x → dot x (diagonal A) = true

theorem dot_second (x a b : Mask n) : dot x (sx a b) = (dot x a ^^ dot x b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ht : tailMask (sx a b) = sx (tailMask a) (tailMask b) := rfl
    simp only [dot, ht, ih, sx]
    cases x 0 <;> cases a 0 <;> cases b 0 <;>
      cases dot (tailMask x) (tailMask a) <;> cases dot (tailMask x) (tailMask b) <;> rfl

theorem wrong_bit {A : Cubic n} {i : Fin n} (a : consistent R A)
    (h : Legal R T) (f : Free R T u) (flip : u i = true) :
    ∃ B, consistent R B ∧ diagonal B i ≠ diagonal A i := by
  let B := triple A T (change T u R.one)
  have eq : diagonal B = sx (diagonal A) u := by
    funext j
    change (diagonal A j ^^ diagonal T j ^^ diagonal (change T u R.one) j) = _
    rw [switched h f]
    simp only [sx]
    cases diagonal A j <;> cases diagonal T j <;> cases u j <;> rfl
  refine ⟨B, ⟨legal_triple a.1 h (preserves h f R.one), ?_⟩, ?_⟩
  · intro y hy
    rw [eq, dot_second, rejected_even h f hy, a.2 y hy]
    rfl
  · rw [eq]
    simp [sx, flip]

#print axioms preserves
#print axioms rejected_even
#print axioms switched
#print axioms wrong_bit

end RejectedCubicProjection
