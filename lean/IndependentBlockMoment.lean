import IndependentBlockSum

/-! First moments of additive scores on a product of finite, unnormalized laws. -/
namespace IndependentBlockSum

def score (localScore : β → α → Nat) : List β → List α → Nat
  | b :: bs, x :: xs => localScore b x + score localScore bs xs
  | _, _ => 0

def sumOn (xs : List α) (f : α → Nat) := (xs.map f).sum

theorem sumOn_add (xs : List α) (f g : α → Nat) :
    sumOn xs (fun x => f x + g x) = sumOn xs f + sumOn xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumOn, List.map_cons, List.sum_cons] at *
    omega

theorem sumOn_scale (xs : List α) (c : Nat) (f : α → Nat) :
    sumOn xs (fun x => c * f x) = c * sumOn xs f := by
  induction xs with
  | nil => simp [sumOn]
  | cons x xs ih =>
    simp only [sumOn, List.map_cons, List.sum_cons] at *
    rw [ih, Nat.mul_add]

theorem sumOn_le (xs : List α) (f g : α → Nat) (h : ∀ x ∈ xs, f x ≤ g x) :
    sumOn xs f ≤ sumOn xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem sumOn_const (xs : List α) (k : Nat) : sumOn xs (fun _ => k) = xs.length*k := by
  induction xs with
  | nil => simp [sumOn]
  | cons x xs ih =>
    simp only [sumOn, List.map_cons, List.sum_cons] at *
    rw [ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem sumOn_right (xs : List α) (f : α → Nat) (k : Nat) :
    sumOn xs (fun x => f x * k) = sumOn xs f * k := by
  simpa only [Nat.mul_comm] using sumOn_scale xs k f

private theorem sumOn_pairs (xs : List α) (ys : List (List α)) (f : List α → Nat) :
    sumOn (xs.flatMap fun x => ys.map (x :: ·)) f =
      sumOn xs (fun x => sumOn ys (fun y => f (x :: y))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumOn, List.flatMap_cons, List.map_append, sumAppend, List.map_cons,
      List.sum_cons, List.map_map, Function.comp_def] at *
    rw [ih]

def mass (choices : β → List α) (w : β → α → Nat) (bs : List β) :=
  sumOn (tuples choices bs) (weight w bs)

def moment (choices : β → List α) (w c : β → α → Nat) (bs : List β) :=
  sumOn (tuples choices bs) (fun x => weight w bs x * score c bs x)

theorem mass_cons (choices : β → List α) (w : β → α → Nat) (b : β) (bs : List β) :
    mass choices w (b :: bs) = sumOn (choices b) (w b) * mass choices w bs := by
  simp only [mass, tuples, sumOn_pairs, weight, sumOn_scale, sumOn_right]

theorem moment_cons (choices : β → List α) (w c : β → α → Nat) (b : β) (bs : List β) :
    moment choices w c (b :: bs) =
      sumOn (choices b) (fun x => w b x * c b x) * mass choices w bs +
      sumOn (choices b) (w b) * moment choices w c bs := by
  have term (x : α) (y : List α) :
      (w b x * weight w bs y) * (c b x + score c bs y) =
        (w b x * c b x) * weight w bs y + w b x * (weight w bs y * score c bs y) := by
    rw [Nat.mul_add]; ac_rfl
  simp only [moment, mass, tuples, sumOn_pairs, weight, score, term, sumOn_add, sumOn_scale,
    sumOn_right]

/-- The ratio is controlled by adding the certified local numerators. No partition
function is divided out, so this also covers zero-mass fibers. -/
theorem moment_cap (choices : β → List α) (w c : β → α → Nat) (D : Nat) (cap : β → Nat)
    (localCap : ∀ b, D * sumOn (choices b) (fun x => w b x * c b x) ≤
      cap b * sumOn (choices b) (w b)) (bs : List β) :
    D * moment choices w c bs ≤ sumOn bs cap * mass choices w bs := by
  induction bs with
  | nil => simp [moment, mass, tuples, sumOn, weight, score]
  | cons b bs ih =>
    rw [moment_cons, mass_cons]
    change _ ≤ (cap b + sumOn bs cap) * _
    rw [Nat.mul_add, Nat.add_mul]
    apply Nat.add_le_add
    · simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (mass choices w bs) (localCap b)
    · have h := Nat.mul_le_mul_left (sumOn (choices b) (w b)) ih
      simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using h

end IndependentBlockSum

