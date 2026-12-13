namespace ClusterTensionSigns

def small (x : Int) : Prop := -1 ≤ x ∧ x ≤ 1

theorem coupled (t z r : Int) (ht : small t) (hz : small z) (hr : small r)
    (h : (2*r - t - z) % 5 = 0) :
    (t = 0 ↔ z = 0) ∧ (t = 0 → r = 0) := by
  unfold small at *
  omega

variable {E V : Type}

def proper (a b : E → V) : Prop :=
  ∃ c : V → Int, ∀ e, c (a e) % 3 ≠ c (b e) % 3

def gradient (a b : E → V) (z : E → Int) : Prop :=
  ∃ c : V → Int, ∀ e, (c (a e) - c (b e) - z e) % 3 = 0

def full (a b : E → V) : Prop :=
  ∃ z : E → Int, gradient a b z ∧ ∀ e, z e = 1 ∨ z e = -1

def partialRow (a b : E → V) : Prop :=
  ∃ (z r : E → Int) (t : Int),
    gradient a b z ∧ small t ∧
    (∀ e, small (z e) ∧ small (r e) ∧ (2*r e - t - z e) % 5 = 0) ∧
    (t ≠ 0 ∨ ∃ e, z e ≠ 0 ∨ r e ≠ 0)

theorem fullIff (a b : E → V) : full a b ↔ proper a b := by
  constructor
  · rintro ⟨z, ⟨c, hc⟩, nz⟩
    refine ⟨c, fun e => ?_⟩
    specialize hc e
    specialize nz e
    omega
  · rintro ⟨c, hc⟩
    let z := fun e => if (c (a e) - c (b e)) % 3 = 1 then (1 : Int) else -1
    refine ⟨z, ⟨c, fun e => ?_⟩, fun e => ?_⟩
    · specialize hc e
      unfold z
      split <;> omega
    · unfold z
      split <;> omega

theorem rowIff (a b : E → V) : partialRow a b ↔ proper a b := by
  rw [← fullIff]
  constructor
  · rintro ⟨z, r, t, h, ht, hrow, nz⟩
    have same (e : E) := coupled t (z e) (r e) ht (hrow e).1
      (hrow e).2.1 (hrow e).2.2
    have nt : t ≠ 0 := by
      intro e
      rcases nz with f | ⟨i, f | f⟩
      · exact f e
      · exact f ((same i).1.mp e)
      · exact f ((same i).2 e)
    refine ⟨z, h, fun e => ?_⟩
    have ne : z e ≠ 0 := fun g => nt ((same e).1.mpr g)
    have bound := (hrow e).1
    unfold small at bound
    omega
  · rintro ⟨z, h, nz⟩
    refine ⟨z, fun e => if z e = 1 then 1 else 0, 1, h,
      by unfold small; decide, fun e => ?_, Or.inl (by decide)⟩
    rcases nz e with g | g <;> simp [g, small] <;> decide

/-- After eliminating the saturated clusters, this is the extra count
    on the single remaining cluster in its original orientation. -/
theorem marker (t h k b : Int) (unit : t = 1 ∨ t = -1)
    (bits : 0 ≤ k ∧ k ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1) (range : 0 ≤ h ∧ h ≤ 13)
    (three : (t*(h+k+b)) % 3 = 0) (five : (t*(h+k+b)) % 5 = 0) :
    b = k ∧ h = 13*k := by
  rcases unit with rfl | rfl <;> omega

#print axioms coupled
#print axioms fullIff
#print axioms rowIff
#print axioms marker

end ClusterTensionSigns
