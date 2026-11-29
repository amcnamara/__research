import ShortParityBoundary

/-! Integer Fourier inversion and parity separation on the full finite Boolean cube. -/
namespace AffineProjection
open ShortParity

def cons (b : Bool) (v : Mask n) : Mask (n+1) := Fin.cases b v
@[simp] theorem cons_zero (b : Bool) (v : Mask n) : cons b v 0 = b := rfl
@[simp] theorem cons_succ (b : Bool) (v : Mask n) (i : Fin n) : cons b v i.succ = v i := rfl
@[simp] theorem tail_cons (b : Bool) (v : Mask n) : tailMask (cons b v) = v := rfl
@[simp] theorem cons_eta (v : Mask (n+1)) : cons (v 0) (tailMask v) = v := by
  funext i; exact Fin.cases rfl (fun _ => rfl) i

theorem dot_comm (a b : Mask n) : dot a b = dot b a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((a 0 && b 0) ^^ _) = ((b 0 && a 0) ^^ _)
    rw [Bool.and_comm, ih (tailMask a) (tailMask b)]

theorem dot_right (a b c : Mask n) : dot a (sx b c) = (dot a b ^^ dot a c) := by
  rw [dot_comm, dot_sx, dot_comm b, dot_comm c]

def Spanned : List (Mask n) → Mask n → Prop
  | [], a => a = emptyMask
  | p::ps, a => Spanned ps a ∨ Spanned ps (sx a p)

def Kills (rows : List (Mask n)) (v : Mask n) := ∀ p ∈ rows, dot p v = false

theorem span_killed (h : Spanned rows a) (hv : Kills rows v) : dot a v = false := by
  induction rows generalizing a with
  | nil => change a = emptyMask at h; simp [h]
  | cons p ps ih =>
    have tail : Kills ps v := fun q hq => hv q (by simp [hq])
    rcases h with first | second
    · exact ih first tail
    · have eq := ih second tail
      simpa [dot_sx, hv p (by simp)] using eq

/-- Construct a parity witness to exclusion from the row span. At the last
row the two shorter witnesses distinguish a and a+p respectively. -/
theorem separation (miss : ¬ Spanned rows a) : ∃ v, Kills rows v ∧ dot a v = true := by
  classical
  induction rows generalizing a with
  | nil =>
    have hit : ∃ i, a i = true := by
      apply Classical.byContradiction; intro allFalse; apply miss; funext i
      cases e : a i with
      | false => rfl
      | true => exact False.elim (allFalse ⟨i,e⟩)
    obtain ⟨i,hi⟩ := hit
    exact ⟨unitMask i, by simp [Kills], by rw [dot_comm, dot_unit, hi]⟩
  | cons p ps ih =>
    obtain ⟨x,kx,ax⟩ := ih (a := a) (fun h => miss (Or.inl h))
    obtain ⟨y,ky,ay⟩ := ih (a := sx a p) (fun h => miss (Or.inr h))
    rw [dot_sx] at ay
    have add (v : Mask _) (old : Kills ps v) (head : dot p v = false) : Kills (p::ps) v := by
      intro q hq; rcases List.mem_cons.mp hq with eq | hm
      · simpa [eq] using head
      · exact old q hm
    cases px : dot p x with
    | false => exact ⟨x, add x kx px, ax⟩
    | true =>
      cases py : dot p y with
      | false => exact ⟨y, add y ky py, by simpa [py] using ay⟩
      | true =>
        have zero : dot a y = false := by simpa [py] using ay
        refine ⟨sx x y, add _ ?_ (by simp [dot_right,px,py]), by simp [dot_right,ax,zero]⟩
        intro q hq; simp [dot_right, kx q hq, ky q hq]

def cube : {n : Nat} → (Mask n → Int) → Int
  | 0, f => f emptyMask
  | _+1, f => cube (fun x => f (cons false x)) + cube (fun x => f (cons true x))

theorem cube_add (f g : Mask n → Int) : cube (fun x => f x + g x) = cube f + cube g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [cube, ih]; omega

theorem cube_scale (f : Mask n → Int) (c : Int) : cube (fun x => f x*c) = cube f * c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [cube, ih, Int.add_mul]

theorem cube_swap (f : Mask n → Mask m → Int) :
    cube (fun x => cube (f x)) = cube (fun y => cube (fun x => f x y)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change cube (fun x => cube (f (cons false x))) + cube (fun x => cube (f (cons true x))) = _
    rw [ih, ih, ← cube_add]; rfl

private theorem unique0 (x : Mask 0) : x = emptyMask := by funext i; exact Fin.elim0 i
private theorem cons_sx (b : Bool) (x : Mask n) (d : Mask (n+1)) :
    sx (cons b x) d = cons (b ^^ d 0) (sx x (tailMask d)) := by
  funext i; exact Fin.cases rfl (fun _ => rfl) i

theorem cube_shift (f : Mask n → Int) (d : Mask n) : cube (fun x => f (sx x d)) = cube f := by
  induction n with
  | zero => simp [cube, unique0 d]
  | succ n ih =>
    change cube (fun x => f (sx (cons false x) d)) + cube (fun x => f (sx (cons true x) d)) = _
    simp only [cons_sx]
    rw [ih (fun x => f (cons (false ^^ d 0) x)), ih (fun x => f (cons (true ^^ d 0) x))]
    cases d 0 <;> simp [cube, Int.add_comm]

theorem cube_nonneg (f : Mask n → Int) (h : ∀ x, 0 ≤ f x) : 0 ≤ cube f := by
  induction n with
  | zero => exact h _
  | succ n ih => exact Int.add_nonneg (ih _ (fun x => h _)) (ih _ (fun x => h _))

theorem atom_le_cube (f : Mask n → Int) (h : ∀ x, 0 ≤ f x) (x : Mask n) : f x ≤ cube f := by
  induction n with
  | zero => rw [unique0 x]; exact Int.le_refl _
  | succ n ih =>
    have lo := ih (fun u => f (cons (x 0) u)) (fun _ => h _) (tailMask x)
    rw [cons_eta] at lo
    have h0 := cube_nonneg (fun u => f (cons false u)) (fun _ => h _)
    have h1 := cube_nonneg (fun u => f (cons true u)) (fun _ => h _)
    cases e : x 0 <;> rw [e] at lo <;> simp only [cube] <;> omega

private theorem cons_inj (b c : Bool) (x y : Mask n) :
    cons b x = cons c y ↔ b=c ∧ x=y := by
  constructor
  · intro eq; exact ⟨congrFun eq 0, congrArg tailMask eq⟩
  · rintro ⟨rfl,rfl⟩; rfl

open Classical in
theorem cube_spike (x : Mask n) (f : Mask n → Int) :
    cube (fun y => if y=x then f y else 0) = f x := by
  classical
  induction n with
  | zero => simp [cube, unique0 x]
  | succ n ih =>
    rw [←cons_eta x]
    generalize x 0 = b
    generalize tailMask x = rest
    have z : cube (fun _ : Mask n => (0:Int)) = 0 := by
      simpa using cube_scale (fun _ : Mask n => (1:Int)) 0
    cases b <;> simp [cube, cons_inj, ih, z]

def walsh (f : Mask n → Int) (a : Mask n) := cube (fun x => f x * spin (dot a x))

theorem walsh_scale (f : Mask n → Int) (c : Int) (a : Mask n) :
    walsh (fun x => f x*c) a = walsh f a * c := by
  unfold walsh
  simp only [Int.mul_right_comm (f _) c _, cube_scale]

private theorem split_walsh (f : Mask (n+1) → Int) (b : Bool) (a : Mask n) :
    walsh f (cons b a) = walsh (fun x => f (cons false x)) a +
      walsh (fun x => f (cons true x)) a * spin b := by
  unfold walsh
  simp only [cube, dot, cons_zero, tail_cons, Bool.and_false, Bool.and_true, Bool.false_xor,
    spin_xor]
  congr 1
  rw [←cube_scale]
  congr 1; funext x; ac_rfl

theorem walsh_injective (f g : Mask n → Int) (eq : ∀ a, walsh f a = walsh g a) :
    ∀ x, f x = g x := by
  induction n with
  | zero => intro x; simpa [walsh, cube, dot, spin, unique0 x] using eq emptyMask
  | succ n ih =>
    have pair (a : Mask n) := And.intro (eq (cons false a)) (eq (cons true a))
    simp only [split_walsh, spin, Bool.false_eq_true, if_false, if_true, Int.mul_one,
      Int.mul_neg, Int.mul_one] at pair
    have lo (a : Mask n) : walsh (fun x => f (cons false x)) a =
        walsh (fun x => g (cons false x)) a := by have := pair a; omega
    have hi (a : Mask n) : walsh (fun x => f (cons true x)) a =
        walsh (fun x => g (cons true x)) a := by have := pair a; omega
    intro x
    rw [←cons_eta x]
    cases x 0
    · exact ih _ _ lo _
    · exact ih _ _ hi _

#print axioms separation
#print axioms walsh_injective
end AffineProjection
