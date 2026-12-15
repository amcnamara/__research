import Mathlib.Data.List.Basic

/-!
'permit r L x R' means a valid certificate for omitting the zero reply
at x, with a known feasible sentinel first, then L ++ [x] ++ R.
Witnesses have r bits still unchosen. A forced error at x says precisely
that x extends and nothing in R does. Neither extension nor emptiness
is used by the verifier at an intermediate step.
-/

namespace PublicFirstError

abbrev Word := List Bool
abbrev Row := List Word
abbrev Permission := ℕ → Row → Word → Row → Prop

def existsWord (F : Word → Prop) (r : ℕ) (x : Word) :=
  ∃ w, w.length = r ∧ F (x ++ w)

def empty (F : Word → Prop) (r : ℕ) (xs : Row) :=
  ∀ x ∈ xs, ¬existsWord F r x

def level (n r : ℕ) (xs : Row) :=
  ∀ x ∈ xs, x.length + r = n

/-- The first guard can be retained. Only deleting a real bucket is useful.
Assume availability solely when the guard is the only feasible alternative. -/
structure Rule (F : Word → Prop) (permit : Permission) (n t : ℕ) : Prop where
  sound : ∀ r L x R, (L ++ x :: R).length = t+1 → level n r (L ++ x :: R) →
    permit r L x R → ¬(existsWord F r x ∧ empty F r R)
  available : ∀ r xs, xs.length = t+1 → level n r xs → empty F r xs →
    ∃ L x R, xs = L ++ x :: R ∧ permit r L x R

def expand : Row → Row
  | [] => []
  | x :: xs => (x ++ [false]) :: (x ++ [true]) :: expand xs

variable {F : Word → Prop} {permit : Permission} {n t r : ℕ} {xs : Row}

theorem split (x : Word) : existsWord F (r+1) x ↔
    existsWord F r (x ++ [false]) ∨ existsWord F r (x ++ [true]) := by
  constructor
  · rintro ⟨_ | ⟨b,w⟩,h,g⟩
    · simp at h
    · simp only [List.length_cons, Nat.succ.injEq] at h
      cases b
      · exact Or.inl ⟨w,h,by simpa using g⟩
      · exact Or.inr ⟨w,h,by simpa using g⟩
  · rintro (⟨w,h,g⟩ | ⟨w,h,g⟩)
    · exact ⟨false::w, by simp [h], by simpa using g⟩
    · exact ⟨true::w, by simp [h], by simpa using g⟩

theorem expand_size (ys : Row) : (expand ys).length = ys.length + ys.length := by
  induction ys with
  | nil => rfl
  | cons x l h => simp only [expand, List.length_cons,h]; omega

theorem expand_level (h : level n (r+1) xs) : level n r (expand xs) := by
  induction xs with
  | nil => simp [expand,level]
  | cons x l ih =>
    have hn := h x (by simp)
    have tl := ih (fun y hy => h y (by simp [hy]))
    intro z hz
    simp only [expand,List.mem_cons] at hz
    rcases hz with rfl|rfl|hl
    · simp; omega
    · simp; omega
    · exact tl z hl

theorem expand_empty (ys : Row) : empty F r (expand ys) ↔ empty F (r+1) ys := by
  induction ys with
  | nil => simp [empty,expand]
  | cons x l ih =>
    simp only [empty] at ih
    simp [empty, expand, ih, split, and_assoc]

/-- A run of k successful calls on the first t+1 positions each time. -/
def shrink (P : Permission) (t r : ℕ) (next : Row → Prop) : ℕ → Row → Prop
  | 0, xs => next xs
  | k+1, xs => ∃ L x R tail, xs = (L ++ x :: R) ++ tail ∧
    (L ++ x :: R).length = t+1 ∧ P r L x R ∧ shrink P t r next k ((L ++ R) ++ tail)

theorem shrink_empty (law : Rule F permit n t) (next : Row → Prop)
    (ih : ∀ ys : Row, ys.length = t → level n r ys → (next ys ↔ empty F r ys))
    (k : ℕ) (size : xs.length = t+k) (ok : level n r xs) :
    shrink permit t r next k xs ↔ empty F r xs := by
  induction k generalizing xs with
  | zero => exact ih _ size ok
  | succ k step =>
    constructor
    · rintro ⟨L,x,R,tail,rfl,num,cert,rest⟩
      have len : ((L ++ R) ++ tail).length = t+k := by
        simp only [List.length_append,List.length_cons] at *
        omega
      have good : level n r ((L ++ R) ++ tail) := by
        refine fun y hy => ok y ?_
        simp at hy ⊢
        tauto
      have h := (step len good).mp rest
      have block : level n r (L ++ x :: R) := by
        intro y hy
        exact ok y (List.mem_append_left _ hy)
      have suffix : empty F r R := fun y hy => h y (by simp [hy])
      have no : ¬existsWord F r x := fun hx => law.sound r L x R num block cert ⟨hx,suffix⟩
      intro y hy
      by_cases same : y = x
      · exact same.symm ▸ no
      · apply h y
        simpa [same] using hy
    · intro none
      let row := xs.take (t+1)
      let tail := xs.drop (t+1)
      have hs : xs = row ++ tail := (List.take_append_drop _ _).symm
      have len : row.length = t+1 := by
        simp only [row,List.length_take,size]
        omega
      have sub : ∀ y ∈ row, y ∈ xs := by
        intro y hy
        rw [hs]
        exact List.mem_append_left _ hy
      obtain ⟨L,x,R,e,cert⟩ := law.available r row len (fun y h => ok y (sub y h))
          (fun y h => none y (sub y h))
      rw [e] at hs len
      have sub' : ∀ y ∈ (L ++ R) ++ tail, y ∈ xs := by
        intro y hy
        rw [hs]
        simp at hy ⊢
        tauto
      refine ⟨L,x,R,tail,hs,len,cert,(step ?_ (fun y hy => ok y (sub' y hy))).mpr
        (fun y hy => none y (sub' y hy))⟩
      rw [hs] at size
      simp only [List.length_append,List.length_cons] at *
      omega

/-- Each layer uses exactly t calls and keeps t prefixes, counting repeats.
Only the terminal words need an evaluation of F. -/
def checks (F : Word → Prop) (P : Permission) (t : ℕ) : ℕ → Row → Prop
  | 0, xs => ∀ x ∈ xs, ¬ F x
  | r+1, xs => shrink P t r (checks F P t r) t (expand xs)

theorem layer (law : Rule F permit n t) (sz : xs.length = t) (ok : level n r xs) :
    checks F permit t r xs ↔ empty F r xs := by
  induction r generalizing xs with
  | zero => simp [checks,empty,existsWord]
  | succ r ih =>
    rw [checks, shrink_empty law _ (fun _ => ih) t (by rw [expand_size,sz])
        (expand_level ok), expand_empty]

theorem refutation (law : Rule F permit n t) (pos : 0 < t) :
    checks F permit t n (List.replicate t []) ↔ ¬∃ w : Word, w.length = n ∧ F w := by
  have ok : level n n (List.replicate t []) := by
    simp [level,List.mem_replicate]
  rw [layer law (List.length_replicate ..) ok]
  simp [empty,List.mem_replicate,existsWord, pos.ne']

#print axioms split
#print axioms shrink_empty
#print axioms refutation

end PublicFirstError
