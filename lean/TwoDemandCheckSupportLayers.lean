import Std

namespace TwoDemandCheckSupportLayers

variable {I A W : Type}

/-- The symbols available on a short support realize any one value
    at its head with zero at all remaining positions. -/
structure Evaluation (I A W : Type) where
  point : W → I → A
  neutral : A
  check : I → A → Nat
  zero : ∀ i, check i neutral = 0
  live : I → Bool

def total (xs : List I) (f : I → Nat) : Nat := (xs.map f).sum

theorem restrictTotal (xs : List I) (p : I → Bool) (f : I → Nat)
    (h : ∀ i ∈ xs, p i = false → f i = 0) :
    total xs f = total (xs.filter p) f := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have t := ih (by intro j hj; exact h j (by simp [hj]))
    unfold total at *
    cases e : p i with
    | true => simp [e,t]
    | false => simp [e, h i (by simp) e, t]

theorem zeros (xs : List I) (f : I → Nat) (h : ∀ i ∈ xs, f i = 0) :
    total xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have t := ih (by intro j hj; exact h j (by simp [hj]))
    unfold total at *
    simp [h i (by simp),t]

/-- A nonzero restricted functional on a code with interpolation
    strength k cannot be supported on k or fewer blocks. -/
theorem touches (e : Evaluation I A W) (xs : List I) (q k : Nat)
    (off : ∀ i ∈ xs, e.live i = false → ∀ a, e.check i a = 0)
    (on : ∀ i ∈ xs, e.live i = true → ∃ a, e.check i a % q ≠ 0)
    (orthogonal : ∀ w, total xs (fun i => e.check i (e.point w i)) % q = 0)
    (interpolate : ∀ i ys, xs.filter e.live = i :: ys → ys.length < k →
      ∀ a, ∃ w, e.point w i = a ∧ ∀ j ∈ ys, e.point w j = e.neutral)
    (nz : xs.filter e.live ≠ []) :
    k < (xs.filter e.live).length := by
  cases eq : xs.filter e.live with
  | nil => exact False.elim (nz eq)
  | cons i ys =>
    have hi : i ∈ xs.filter e.live := by simp [eq]
    obtain ⟨mem,vis⟩ := List.mem_filter.mp hi
    obtain ⟨a,ha⟩ := on i mem vis
    by_cases le : ys.length < k
    · obtain ⟨w,hd,tl⟩ := interpolate i ys eq le a
      have h := orthogonal w
      rw [restrictTotal xs e.live _ (by intro j hj h0; exact off j hj h0 _), eq] at h
      have hz := zeros ys (fun j => e.check j (e.point w j))
          (by intro j hj; simp only [tl j hj, e.zero j])
      unfold total at h hz
      simp [hd,hz] at h
      exact False.elim (ha h)
    · simp; omega

theorem sumBound (xs : List I) (p : I → Bool) (w : I → Nat) (m b : Nat)
    (localPrice : ∀ i ∈ xs, p i = true → m ≤ b * w i) :
    m * (xs.filter p).length ≤ b * total xs w := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih =>
    have t := ih (by intro j hj; exact localPrice j (by simp [hj]))
    unfold total at *
    cases e : p i with
    | true =>
      have h := localPrice i (by simp) e
      simp [e, Nat.mul_add]
      omega
    | false =>
      simp [e, Nat.mul_add]
      omega

/-- Either the lower quotient sees the check somewhere, or every
    nonzero restriction annihilates the full middle space. -/
theorem support (xs : List I) (low high : I → Bool) (w : I → Nat)
    (m : Nat) (pos : 0 < m)
    (hit : xs.filter low ≠ [] ∨ xs.filter high ≠ [])
    (interLow : xs.filter low ≠ [] → xs.length < 32 * (xs.filter low).length)
    (interHigh : xs.filter high ≠ [] → xs.length < 256 * (xs.filter high).length)
    (small : ∀ i ∈ xs, low i = true → m ≤ 8192 * w i)
    (large : xs.filter low = [] → ∀ i ∈ xs, high i = true → m ≤ 1024 * w i) :
    m * xs.length < 262144 * total xs w := by
  by_cases miss : xs.filter low = []
  · have t := Nat.mul_lt_mul_of_pos_left (interHigh (hit.resolve_left (by simp [miss]))) pos
    rw [Nat.mul_left_comm] at t
    have h := sumBound xs high w m 1024 (large miss)
    omega
  · have t := Nat.mul_lt_mul_of_pos_left (interLow miss) pos
    rw [Nat.mul_left_comm] at t
    have h := sumBound xs low w m 8192 small
    omega

#print axioms restrictTotal
#print axioms zeros
#print axioms touches
#print axioms sumBound
#print axioms support

end TwoDemandCheckSupportLayers
