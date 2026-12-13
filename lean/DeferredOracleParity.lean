import Std

/-! The mask register of a private Fourier implementation of a random file.
One step may be a real phase query or an inert address. -/

namespace DeferredOracleParity

abbrev Mask := List Bool

def flipAll (s : Mask) : Mask := s.map Bool.not

def weight (s : Mask) : Nat := s.countP id

def toggle (i : Nat) : Mask → Mask
  | [] => []
  | bit :: tail => match i with
    | 0 => (!bit) :: tail
    | j+1 => bit :: toggle j tail

def walk (queries : List Nat) (s : Mask) : Mask := queries.foldr toggle s

theorem flip_length (s : Mask) : (flipAll s).length = s.length := by
  simp [flipAll]

theorem flip_twice (s : Mask) : flipAll (flipAll s) = s := by
  induction s with
  | nil => rfl
  | cons b s ih => simp [flipAll] at ih ⊢; exact ih

theorem weight_pair (s : Mask) : weight s + weight (flipAll s) = s.length := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    cases b <;> simp [weight, flipAll, List.countP_cons] at ih ⊢ <;> omega

theorem toggle_commutes (i : Nat) (s : Mask) :
    toggle i (flipAll s) = flipAll (toggle i s) := by
  induction s generalizing i with
  | nil => simp [flipAll, toggle]
  | cons b s ih =>
    cases i with
    | zero => simp [flipAll, toggle]
    | succ i => exact congrArg (List.cons (!b)) (ih i)

theorem walk_commutes (q : List Nat) (s : Mask) :
    walk q (flipAll s) = flipAll (walk q s) := by
  induction q with
  | nil => rfl
  | cons i q ih => exact (congrArg (toggle i) ih).trans (toggle_commutes i (walk q s))

theorem one_query (i : Nat) (s : Mask) :
    (toggle i s).length = s.length ∧ weight (toggle i s) ≤ weight s + 1 := by
  induction s generalizing i with
  | nil => simp [toggle]
  | cons b s ih =>
    cases i with
    | zero => cases b <;> simp [toggle, weight, List.countP_cons] <;> omega
    | succ i =>
      obtain ⟨len, inc⟩ := ih i
      cases b <;> simp [weight, toggle, len, List.countP_cons] at inc ⊢ <;> omega

def history (width : Nat) (q : List Nat) : Mask :=
  walk q (List.replicate width false)

theorem history_size (width : Nat) (q : List Nat) :
    (history width q).length = width ∧ weight (history width q) ≤ q.length := by
  induction q with
  | nil => simp [history, walk, weight, List.countP_replicate]
  | cons i q ih =>
    obtain ⟨len, inc⟩ := one_query i (history width q)
    exact ⟨len.trans ih.1, Nat.le_trans inc (Nat.add_le_add_right ih.2 1)⟩

def delta (s t : Mask) : Int := if s = t then 1 else 0

/-- Inner product before division by the common normalization two. -/
def pairGram (sign : Int) (s t : Mask) : Int :=
  delta s t + sign * delta s (flipAll t) + sign * delta (flipAll s) t +
    sign * sign * delta (flipAll s) (flipAll t)

theorem orthogonal_pairs (s t : Mask) (lengths : s.length = t.length)
    (short : weight s + weight t < s.length)
    (sign : Int) (unit : sign * sign = 1) :
    pairGram sign s t = 2 * delta s t := by
  have h₁ : s ≠ flipAll t := by
    intro e
    have a := weight_pair t
    rw [← e] at a
    omega
  have h₂ : flipAll s ≠ t := by
    intro e
    have a := weight_pair s
    rw [e] at a
    omega
  have h₃ : flipAll s = flipAll t ↔ s = t := by
    constructor
    · intro e
      simpa only [flip_twice] using congrArg flipAll e
    · exact congrArg flipAll
  simp only [pairGram, unit, delta, h₁, h₂, h₃, if_false, Int.mul_zero, Int.one_mul]
  omega

/-- All histories before ceil(width/2) support one simultaneous isometry,
even if they revisit the same field or their final masks coincide. -/
theorem history_isometry (width : Nat) (q r : List Nat)
    (early : q.length + r.length < width) (sign : Int) (unit : sign * sign = 1) :
    pairGram sign (history width q) (history width r) =
      2 * delta (history width q) (history width r) := by
  obtain ⟨eq, hq⟩ := history_size width q
  obtain ⟨er, hr⟩ := history_size width r
  exact orthogonal_pairs _ _ (eq.trans er.symm) (by omega) sign unit

#print axioms history_isometry
#print axioms walk_commutes

end DeferredOracleParity
