import Init

namespace KeepingOneFilteredBlockSeparate

/- Boolean evaluations of an ordinary degree-bounded proof. Low means that
   there is room to multiply by one variable. The two-sorted rules require
   this only on the slices in the factor being multiplied. -/

structure System (A : Type) where
  ax : (A → Bool) → Prop
  coord : (A → Bool) → Prop
  low : (A → Bool) → Prop
  empty : low (fun _ => false)
  plus : ∀ {f g}, low f → low g → low (fun a => f a ^^ g a)

variable {A B : Type} {S : System A} {T : System B}

inductive Line (R : System A) : (A → Bool) → Prop
  | zero : Line R (fun _ => false)
  | given {f} : R.ax f → Line R f
  | add {f g} : Line R f → Line R g → Line R (fun a => f a ^^ g a)
  | mul {f x} : Line R f → R.coord x → R.low f → Line R (fun a => x a && f a)

inductive Joint (R : System A) (U : System B) : (A → B → Bool) → Prop
  | zero : Joint R U (fun _ _ => false)
  | left {f} : R.ax f → Joint R U (fun a _ => f a)
  | right {g} : U.ax g → Joint R U (fun _ b => g b)
  | add {f g} : Joint R U f → Joint R U g → Joint R U (fun a b => f a b ^^ g a b)
  | mulL {f x} : Joint R U f → R.coord x → (∀ b, R.low (fun a => f a b)) →
      Joint R U (fun a b => x a && f a b)
  | mulR {f y} : Joint R U f → U.coord y → (∀ a, U.low (f a)) →
      Joint R U (fun a b => y b && f a b)

def parity (f : A → Bool) : List A → Bool
  | [] => false
  | a :: l => f a ^^ parity f l

def nf (r : A → List A) (f : A → Bool) (a : A) := parity f (r a)

theorem parityZero (l : List A) : parity (fun _ => false) l = false := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [parity,ih]

theorem parityAdd (f g : A → Bool) (l : List A) :
    parity (fun x => f x ^^ g x) l = (parity f l ^^ parity g l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [parity,ih,parity,parity]
    cases f a <;> cases g a <;> cases parity f l <;> cases parity g l <;> rfl

/-- A filtered projection on the first system, acting by binary row sums.
    The kernel must be stable only for the allowed low products. -/
structure Pivot (R : System A) where
  rows : A → List A
  unit : nf rows (fun _ => true) = fun _ => true
  kills : ∀ {f}, R.ax f → nf rows f = fun _ => false
  low : ∀ {f}, R.low f → R.low (nf rows f)
  twice : ∀ f, nf rows (nf rows f) = nf rows f
  stable : ∀ {f x}, R.low f → R.coord x → nf rows f = (fun _ => false) →
    nf rows (fun a => x a && f a) = fun _ => false

theorem beforeProduct (P : Pivot S) {x f : A → Bool} (hx : S.coord x) (hf : S.low f) :
    nf P.rows (fun a => x a && f a) = nf P.rows (fun a => x a && nf P.rows f a) := by
  have zero : nf P.rows (fun a => f a ^^ nf P.rows f a) = (fun _ => false) := by
    funext a
    change parity _ _ = _
    rw [parityAdd]
    change (nf P.rows f a ^^ nf P.rows (nf P.rows f) a) = false
    rw [P.twice]
    cases nf P.rows f a <;> rfl
  have h := P.stable (S.plus hf (P.low hf)) hx zero
  have eq : (fun a => x a && (f a ^^ nf P.rows f a)) =
      (fun a => (x a && f a) ^^ (x a && nf P.rows f a)) := by
    funext a
    cases x a <;> simp
  rw [eq] at h
  funext a
  have e := congrFun h a
  unfold nf at e ⊢
  rw [parityAdd] at e
  have vanish {i j : Bool} (h : (i ^^ j) = false) : i = j := by
    cases i <;> cases j <;> simp_all only [Bool.xor_false,Bool.xor_true] <;> trivial
  exact vanish e

theorem jointSum {f : A → B → Bool} (good : ∀ a, Line T (f a)) (l : List A) :
    Line T (fun b => parity (fun a => f a b) l) := by
  induction l with
  | nil => exact .zero
  | cons a l ih => exact .add (good a) ih

theorem lowSum {f : A → B → Bool} (good : ∀ a, T.low (f a)) (l : List A) :
    T.low (fun b => parity (fun a => f a b) l) := by
  induction l with
  | nil => exact T.empty
  | cons a l ih => exact T.plus (good a) ih

theorem project (P : Pivot S) {f : A → B → Bool} (proof : Joint S T f) :
    ∀ a, Line T (fun b => nf P.rows (fun u => f u b) a) := by
  induction proof with
  | zero =>
    intro a
    simp only [nf,parityZero]
    exact .zero
  | @left g hf =>
    intro a
    change Line T (fun _ => nf P.rows g a)
    rw [P.kills hf]
    exact .zero
  | @right g hg =>
    intro a
    have h (b : B) : nf P.rows (fun _ => g b) a = g b := by
      cases g b
      · exact parityZero _
      · exact congrFun P.unit a
    simp only [h]
    exact .given hg
  | add _ _ r s =>
    intro a
    simp only [nf,parityAdd]
    exact .add (r a) (s a)
  | @mulL g x _ hx low ih =>
    intro a
    have good (w : A) : Line T (fun b => x w && nf P.rows (fun u => g u b) w) := by
      cases flag : x w <;> simp [flag]
      · exact .zero
      · exact ih w
    simp only [beforeProduct P hx (low _)]
    exact jointSum good (P.rows a)
  | @mulR g y _ hy low ih =>
    intro a
    have eq (b : B) : nf P.rows (fun u => y b && g u b) a =
        (y b && nf P.rows (fun u => g u b) a) := by
      cases flag : y b <;> simp [flag,nf,parityZero]
    simp only [eq]
    exact .mul (ih a) hy (lowSum low (P.rows a))

theorem separate (P : Pivot S) (a : A) (bad : ¬ Line T (fun _ => true)) :
    ¬ Joint S T (fun _ _ => true) := by
  intro proof
  have h := project P proof a
  rw [P.unit] at h
  exact bad h

#print axioms KeepingOneFilteredBlockSeparate.beforeProduct
#print axioms KeepingOneFilteredBlockSeparate.project
#print axioms KeepingOneFilteredBlockSeparate.separate

end KeepingOneFilteredBlockSeparate
