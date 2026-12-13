/-! The counting step in the obstruction to a single low-rank projection.
    The field evaluation and the independence test supplying the exceptions
    are external. Indices are lists, so repeated evaluation forms count. -/
namespace PermutedCubicRankPrice

variable {ι V R : Type}

theorem row_bound (s : List ι) (f : ι → Nat) (e : ι → Bool) (a b : Nat)
    (h : ∀ x, 512 * f x ≤ a + (if e x then b else 0)) :
    512 * (s.map f).sum ≤ s.length*a + (s.filter e).length*b := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    have t := h x
    cases hx : e x <;>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, hx, Bool.false_eq_true,
        if_false, if_true, List.length_cons, Nat.mul_add, Nat.add_mul, Nat.one_mul] at t ⊢ <;> omega

theorem stage (s : List ι) (f : ι → Nat) (e : ι → Bool) (a b r : Nat)
    (freq : 512 * (s.filter e).length ≤ r * s.length)
    (h : ∀ x, 512 * f x ≤ a * b + (if e x then 512 * b else 0)) :
    512 * (s.map f).sum ≤ (a+r)*s.length*b := by
  refine Nat.le_trans (row_bound s f e (a*b) (512*b) h) ?_
  calc
    _ = a*s.length*b + 512*(s.filter e).length*b := by
          rw [← Nat.mul_assoc, Nat.mul_comm s.length, ← Nat.mul_assoc (s.filter e).length,
            Nat.mul_comm (s.filter e).length]
    _ ≤ a*s.length*b + r*s.length*b :=
      Nat.add_le_add_left (Nat.mul_le_mul_right b freq) _
    _ = _ := by rw [Nat.add_mul, Nat.add_mul]

/-- A repeated cell is retained at some copy only if its value, restricted
    to the true pinned family, factors through the common observed forms.
    On independent triples two points of one such fiber disagree. -/
theorem projection (s : List ι) (k : Nat) (seen : V → R)
    (volume : ι → ι → ι → Nat) (cell : ι → ι → ι → V → Bool)
    (e₁ : ι → Bool) (e₂ : ι → ι → Bool) (e₃ : ι → ι → ι → Bool)
    (h₁ : 512 * (s.filter e₁).length ≤ 9*s.length)
    (h₂ : ∀ i, 512 * (s.filter (e₂ i)).length ≤ 10*s.length)
    (h₃ : ∀ i j, 512 * (s.filter (e₃ i j)).length ≤ 12*s.length)
    (limit : ∀ i j l, volume i j l ≤ k)
    (uses : ∀ i j l, 0 < volume i j l → ∀ x y, seen x = seen y → cell i j l x = cell i j l y)
    (varies : ∀ i j l, e₁ i = false → e₂ i j = false → e₃ i j l = false →
      ∃ x y, seen x = seen y ∧ cell i j l x ≠ cell i j l y) :
    512 * (s.map fun i => (s.map fun j => (s.map (volume i j)).sum).sum).sum ≤
      31 * (k * s.length * s.length * s.length) := by
  let n := s.length
  have base (i j l : ι) : 512 * volume i j l ≤
      0*k + (if e₃ i j l then 512*k else 0) +
      (if e₂ i j then 512*k else 0) + (if e₁ i then 512*k else 0) := by
    have cap := limit i j l
    by_cases a : e₁ i = true
    · rw [if_pos a]
      omega
    by_cases b : e₂ i j = true
    · rw [if_pos b]
      omega
    by_cases c : e₃ i j l = true
    · rw [if_pos c]
      omega
    obtain ⟨x,y,h,h'⟩ := varies i j l (by simpa using a) (by simpa using b) (by simpa using c)
    have hv : volume i j l = 0 := by
      by_cases ht : volume i j l = 0
      · exact ht
      · exact False.elim (h' (uses i j l (Nat.pos_of_ne_zero ht) x y h))
    simp [hv]
  have all (f : ι → Nat) (b : Nat) (h : ∀ x, f x ≤ b) :
      (s.map f).sum ≤ n*b := by
    have t := row_bound s f (fun _ => false) (512*b) 0 (by
      intro x
      simpa using Nat.mul_le_mul_left 512 (h x))
    rw [Nat.mul_zero, Nat.add_zero, ← Nat.mul_assoc, Nat.mul_comm s.length,
      Nat.mul_assoc] at t
    exact Nat.le_of_mul_le_mul_left t (by decide)
  have middle (i j : ι) (a : e₁ i = false) :
      512 * (s.map (volume i j)).sum ≤ 12*n*k + (if e₂ i j then 512*(n*k) else 0) := by
    cases b : e₂ i j
    · simp only [Bool.false_eq_true, if_false, Nat.add_zero]
      apply stage s _ (e₃ i j) 0 k 12 (h₃ i j)
      intro l
      simpa [a,b] using base i j l
    · have u := Nat.mul_le_mul_left 512 (all _ k (limit i j))
      simp only [if_true]
      omega
  have top (i : ι) :
      512 * (s.map fun j => (s.map (volume i j)).sum).sum ≤
        22*(n*(n*k)) + (if e₁ i then 512*(n*(n*k)) else 0) := by
    cases a : e₁ i
    · simp only [Bool.false_eq_true, if_false, Nat.add_zero]
      rw [← Nat.mul_assoc]
      apply stage s _ (e₂ i) 12 (n*k) 10 (h₂ i)
      intro j
      rw [← Nat.mul_assoc]
      exact middle i j a
    · have u := Nat.mul_le_mul_left 512 (all (fun j => (s.map (volume i j)).sum)
        (n*k) (fun j => all _ k (limit i j)))
      simp only [if_true]
      omega
  refine Nat.le_trans (stage s (fun i => (s.map fun j => (s.map (volume i j)).sum).sum)
    e₁ 22 (n*(n*k)) 9 h₁ top) (Nat.le_of_eq ?_)
  change 31 * n * (n * (n*k)) = 31 * (k*n*n*n)
  ac_rfl

/-- Include every core site and a quarter-core budget for tail errors. -/
theorem missed_pin (D B k selected tail cost : Nat)
    (positive : 0 < D) (layout : 128*D ≤ k*B)
    (projection_bound : 512*selected ≤ 31*(k*B))
    (outside : 4*tail ≤ D) (witness : cost ≤ selected + 8*D + tail) :
    8*cost < k*B + 8*D := by omega

#print axioms projection
#print axioms missed_pin
end PermutedCubicRankPrice
