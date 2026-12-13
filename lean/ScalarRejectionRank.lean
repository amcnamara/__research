import Std

/-! Count twice the support of all nonzero words in the rejected-row kernel.
A public rejection kills its entire row. Every other row is either zero
or can be paired by translation by one kernel element. -/
namespace ScalarRejectionRank

variable {A B : Type}

def total (xs : List A) (f : A → Nat) := (xs.map f).sum

theorem exchange (xs : List A) (ys : List B) (f : A → B → Nat) :
    total xs (fun x => total ys (f x)) =
      total ys (fun y => total xs (fun x => f x y)) := by
  have split (g h : B → Nat) :
      total ys (fun y => g y + h y) = total ys g + total ys h := by
    induction ys with
    | nil => simp [total]
    | cons y ys ih =>
      simp only [total, List.map_cons, List.sum_cons] at *
      omega
  induction xs with
  | nil =>
    clear split
    induction ys with
    | nil => rfl
    | cons y ys ih => simp [total] at ih ⊢; exact ih
  | cons x xs ih =>
    rw [show total (x :: xs) (fun a => total ys (f a)) =
          total ys (f x) + total xs (fun a => total ys (f a)) by simp [total], ih]
    exact (split (f x) (fun y => total xs (fun a => f a y))).symm

def charge (f : B → Bool) (y : B) := 2 * (f y).toNat

theorem reorder {xs ys : List A} (h : xs.Perm ys) (f : A → Nat) :
    total xs f = total ys f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [total, List.map_cons, List.sum_cons] at *; omega
  | swap => simp only [total, List.map_cons, List.sum_cons]; omega
  | trans _ _ ih jk => exact ih.trans jk

theorem paired (ys : List B) (f : B → Bool)
    (h : (∀ y ∈ ys, f y = false) ∨
      ∃ t : B → B, (ys.map t).Perm ys ∧ ∀ y ∈ ys, f (t y) = !(f y)) :
    total ys (charge f) ≤ ys.length := by
  rcases h with none | ⟨t, hp, flip⟩
  · have e : total ys (charge f) = 0 := by
      induction ys with
      | nil => rfl
      | cons y ys ih =>
        have tail := ih (fun x hx => none x (by simp [hx]))
        simp only [total, List.map_cons, List.sum_cons] at tail ⊢
        simp [charge, none y (by simp), tail]
    omega
  · have both (zs : List B) (inv : ∀ z ∈ zs, f (t z) = !(f z)) :
        total zs (charge f) + total (zs.map t) (charge f) = 2 * zs.length := by
      induction zs with
      | nil => rfl
      | cons z zs ih =>
        have tail := ih (fun x hx => inv x (by simp [hx]))
        have pair : charge f z + charge f (t z) = 2 := by
          simp only [charge, inv z (by simp)]
          cases f z <;> rfl
        simp only [total, List.map_cons, List.sum_cons, List.length_cons] at tail ⊢
        omega
    have eq := both ys flip
    have same : total (ys.map t) (charge f) = total ys (charge f) :=
      reorder hp (charge f)
    omega

/-- rows are all scalar addresses and columns are the nonzero kernel elements.
    The upper row bound follows from paired after adding the all-zero word. -/
theorem budget (rows : List A) (cols : List B) (reject : A → Bool)
    (w : A → B → Nat) (d : Nat)
    (far : ∀ y ∈ cols, rows.length ≤ d + total rows (fun x => w x y))
    (bounded : ∀ x ∈ rows, total cols (w x) ≤ cols.length + 1)
    (zero : ∀ x ∈ rows, reject x = true → total cols (w x) = 0) :
    (cols.length + 1)*(rows.filter reject).length ≤ rows.length + cols.length*d := by
  have lower (zs : List B) (sub : ∀ z ∈ zs, z ∈ cols) :
      zs.length * rows.length ≤ zs.length*d +
        total zs (fun z => total rows (fun x => w x z)) := by
    induction zs with
    | nil => simp
    | cons z zs ih =>
      have first := far z (sub z (by simp))
      have tail := ih (fun y hy => sub y (by simp [hy]))
      simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at tail first ⊢
      omega
  have upper (zs : List A) (sub : ∀ z ∈ zs, z ∈ rows) :
      total zs (fun x => total cols (w x)) + (cols.length+1)*(zs.filter reject).length ≤
        (cols.length+1)*zs.length := by
    induction zs with
    | nil => simp [total]
    | cons z zs ih =>
      have h := sub z (by simp)
      have tail := ih (fun y hy => sub y (by simp [hy]))
      have first := bounded z h
      cases e : reject z
      · simp only [total, List.map_cons, List.sum_cons, List.filter_cons, e,
          Bool.false_eq_true, if_false, List.length_cons, Nat.mul_succ] at tail first ⊢
        omega
      · have hit := zero z h e
        simp only [total, List.map_cons, List.sum_cons, List.filter_cons, e,
          if_true, List.length_cons, Nat.mul_succ] at tail hit ⊢
        omega
  have lo := lower cols (fun _ h => h)
  have hi := upper rows (fun _ h => h)
  rw [exchange rows cols w, Nat.succ_mul cols.length rows.length] at hi
  omega

#print axioms paired
#print axioms budget

end ScalarRejectionRank
