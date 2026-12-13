import FiniteAffineProjectionFourier

/-! R consists of the columns of the random embedding, stored as rows
    so that boundary R s is their sum with coefficients s. -/
namespace PrivateMatchingEmbedding

open ShortParity AffineProjection

def inspect (R : System n m) (x : Mask m) : Mask n :=
  fun i => dot (R.row i) x

theorem transpose (R : System n m) (s : Mask n) (x : Mask m) :
    dot (boundary R s) x = dot s (inspect R x) := by
  induction n with
  | zero => simp [dot, boundary, show (s = emptyMask) from funext fun i => Fin.elim0 i]
  | succ n ih =>
    let D : System n m := ⟨fun i => R.row i.succ,emptyMask⟩
    have step :
        boundary R s = sx (if s 0 then R.row 0 else emptyMask)
          (boundary D (tailMask s)) := by
      funext i
      change ((s 0 && R.row 0 i) ^^ _) = _
      cases e : s 0 <;> simp [D,boundary,sx,emptyMask] <;> rfl
    rw [step,dot_sx,ih]
    change _ = ((s 0 && dot (R.row 0) x) ^^ dot (tailMask s) (inspect D x))
    cases e : s 0 <;> simp

/-- With zero noise this is the needed sign. The same noise is preserved. -/
theorem lift (R : System n m) (s u : Mask n) (x z : Mask m)
    (i : Fin n) (noise : Bool) (eq : inspect R x = sx u (unitMask i)) :
    ((dot s u ^^ noise) ^^ dot z x) =
      ((dot (sx z (boundary R s)) x ^^ s i) ^^ noise) := by
  rw [dot_sx,transpose,eq,dot_right,dot_comm s (unitMask i),dot_unit]
  cases dot s u <;> cases noise <;> cases dot z x <;> cases s i <;> rfl

/-- The support shift is uniform for each fixed R, even before checking rank. -/
theorem maskShift (R : System n m) (s : Mask n) (test : Mask m → Int) :
    cube (fun z => test (sx z (boundary R s))) = cube test :=
  cube_shift test _

def change (R : System n m) (i : Fin n) (z : Mask m) : System n m :=
  ⟨fun j => sx (R.row j) (if j=i then z else emptyMask), R.charge⟩

theorem oneColumn (R : System n m) (s : Mask n) (i : Fin n)
    (one : s i = true) (test : Mask m → Int) :
    cube (fun z => test (boundary (change R i z) s)) = cube test := by
  have shift (z : Mask m) : boundary (change R i z) s = sx z (boundary R s) := by
    funext v
    let col : Mask n := fun j => R.row j v
    have eq : (fun j => (change R i z).row j v) =
        sx col (if z v then unitMask i else emptyMask) := by
      funext j
      by_cases h : j=i <;> cases e : z v <;>
        simp [change,sx,col,emptyMask,unitMask,h,e]
    unfold boundary
    rw [eq,dot_right]
    change _ = (z v ^^ dot s col)
    cases e : z v
    · simp [dot_comm s emptyMask]
    · rw [if_pos rfl,dot_comm s (unitMask i),dot_unit,one,Bool.xor_comm]
  simp only [shift]
  exact cube_shift test _

/-- For a good span, at most one candidate can give an exceptional count. -/
theorem unique (R : System n m) (rows : List (Mask m))
    (good : ∀ t, Spanned rows (boundary R t) → t = emptyMask)
    (z : Mask m) (s t : Mask n)
    (hs : Spanned rows (sx z (boundary R s)))
    (ht : Spanned rows (sx z (boundary R t))) : s = t := by
  apply eq_of_sx_empty
  apply good
  apply Classical.byContradiction
  intro miss
  obtain ⟨v,hv,h⟩ := separation miss
  have l := span_killed hs hv
  have r := span_killed ht hv
  rw [boundary_sx,dot_sx] at h
  rw [dot_sx] at l r
  revert l r h
  cases dot z v <;> cases dot (boundary R s) v <;> cases dot (boundary R t) v <;> decide

#print axioms transpose
#print axioms lift
#print axioms maskShift
#print axioms oneColumn
#print axioms unique
end PrivateMatchingEmbedding
