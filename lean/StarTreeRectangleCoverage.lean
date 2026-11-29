import Std.Tactic

/-! A sound existential edge state is one rectangle of leaf outputs. -/
namespace StarTree

structure Rectangle (X Y : Type) where
  left : List X
  right : List Y

variable {X Y K : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq K]

def Rectangle.covers (c : Rectangle X Y) (w : X × Y) : Bool :=
  decide (w.1 ∈ c.left ∧ w.2 ∈ c.right)

def Rectangle.sound (c : Rectangle X Y) (left : X → K) (right : Y → K) : Prop :=
  ∀ x ∈ c.left, ∀ y ∈ c.right, left x = right y

def countWhere {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + countWhere p xs

private theorem count_mono {α : Type} {p q : α → Bool} (xs : List α)
    (hp : ∀ x, p x = true → q x = true) : countWhere p xs ≤ countWhere q xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    by_cases h : p x = true
    · simpa [countWhere, h, hp x h] using ih
    · cases hq : q x <;> simp [countWhere, h, hq] <;> omega

private theorem count_zero {α : Type} (xs : List α) :
    countWhere (fun _ => false) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [countWhere] using ih

private theorem count_union {α : Type} (p q : α → Bool) (xs : List α) :
    countWhere (fun x => p x || q x) xs ≤ countWhere p xs + countWhere q xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    cases h : p x <;> cases g : q x <;> simp [countWhere, h, g] <;> omega

omit [DecidableEq K] in
/-- Every Cartesian state that accepts a pair has a unique common restriction. -/
theorem rectangle_one_value (L : X → K) (R : Y → K) {c : Rectangle X Y}
    (h : c.sound L R) {w v : X × Y} (hw : c.covers w = true) (hv : c.covers v = true) :
    L w.1 = L v.1 := by
  have hw' : w.1 ∈ c.left ∧ w.2 ∈ c.right := of_decide_eq_true hw
  have hv' : v.1 ∈ c.left ∧ v.2 ∈ c.right := of_decide_eq_true hv
  exact (h _ hw'.1 _ hw'.2).trans (h _ hv'.1 _ hw'.2).symm

private theorem one_state_capacity (L : X → K) (R : Y → K) (c : Rectangle X Y)
    (h : c.sound L R) (words : List (X × Y)) {M : Nat}
    (mass : ∀ k, countWhere (fun w => decide (L w.1 = k)) words ≤ M) :
    countWhere c.covers words ≤ M := by
  cases hl : c.left with
  | nil =>
    have miss : c.covers = (fun _ => false) := by funext w; simp [Rectangle.covers, hl]
    rw [miss, count_zero]
    exact Nat.zero_le _
  | cons x xs =>
    apply Nat.le_trans (count_mono words (q := fun w => decide (L w.1 = L x)) ?_) (mass (L x))
    intro w hw
    have ok : w.1 ∈ c.left ∧ w.2 ∈ c.right := of_decide_eq_true hw
    apply decide_eq_true
    exact (h _ ok.1 _ ok.2).trans (h x (by simp [hl]) _ ok.2).symm

/-- Count the actual covered records. Repetitions in the target list carry their full weight. -/
theorem sound_tree_state_capacity (L : X → K) (R : Y → K) (states : List (Rectangle X Y))
    (words : List (X × Y)) {M : Nat} (mass : ∀ k, countWhere (fun w => decide (L w.1 = k)) words ≤ M)
    (sound : ∀ c ∈ states, c.sound L R) :
    countWhere (fun w => states.any (fun c => c.covers w)) words ≤ states.length * M := by
  induction states with
  | nil => simp [count_zero]
  | cons c cs ih =>
    have one := one_state_capacity L R c (sound c (by simp)) words mass
    have rest := ih (fun s hs => sound s (by simp [hs]))
    have both := count_union c.covers (fun w => cs.any (fun s => s.covers w)) words
    simp only [List.any_cons, List.length_cons, Nat.succ_mul]
    omega

end StarTree
