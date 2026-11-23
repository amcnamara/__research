import PhysicalPnp.WarmTerminal

/-! Every separating cut bounds the equilibrium odds between two externally
clamped terminal patterns of an actual signed network. The spins inside the
network are summed freely on both sides of the comparison. -/

namespace PhysicalPnp.WarmTerminal

open SignedCut (Network)

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J]

def pinned (left right : Finset V) (b : Bool) (x : V → Bool) : Prop :=
  (∀ v ∈ left, x v = b) ∧ (∀ v ∈ right, x v = false)

instance (left right : Finset V) (b : Bool) (x : V → Bool) : Decidable (pinned left right b x) := by
  unfold pinned
  infer_instance

def sector (G : Network V J) (left right : Finset V) (b : Bool) (z : ℚ) :=
  ∑ x : V → Bool, if pinned left right b x then z^(SignedCut.energy G x) else 0

def flipEquiv (side : V → Bool) : (V → Bool) ≃ (V → Bool) where
  toFun x := SignedCut.flip x side
  invFun x := SignedCut.flip x side
  left_inv x := by funext i; cases a : x i <;> cases s : side i <;> simp [SignedCut.flip,a,s]
  right_inv x := by funext i; cases a : x i <;> cases s : side i <;> simp [SignedCut.flip,a,s]

theorem sector_pos (G : Network V J) (left right : Finset V) (apart : Disjoint left right) (b : Bool)
    {z : ℚ} (pos : 0 < z) : 0 < sector G left right b z := by
  let x : V → Bool := fun v => if v ∈ left then b else false
  have fixed : pinned left right b x := ⟨fun _ inL => if_pos inL,
    fun _ inR => if_neg (fun inL => Finset.disjoint_left.mp apart inL inR)⟩
  apply Finset.sum_pos'
  · intro x _
    split <;> positivity
  · exact ⟨x, Finset.mem_univ _, by rw [if_pos fixed]; positivity⟩

theorem separating_cut (G : Network V J) (left right : Finset V) (side : V → Bool)
    (on : ∀ v ∈ left, side v = true) (off : ∀ v ∈ right, side v = false)
    (b : Bool) {z : ℚ} (pos : 0 ≤ z) (warm : z ≤ 1) :
    z^(cutSize G side) * sector G left right b z ≤ sector G left right (!b) z := by
  unfold sector
  rw [Finset.mul_sum, ← (flipEquiv side).sum_comp
    (fun x => if pinned left right (!b) x then z^(SignedCut.energy G x) else 0)]
  apply Finset.sum_le_sum
  intro x _
  by_cases yes : pinned left right b x
  · have flipped : pinned left right (!b) ((flipEquiv side) x) := by
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · simp [flipEquiv, SignedCut.flip, yes.1 v hv, on v hv]
      · simp [flipEquiv, SignedCut.flip, yes.2 v hv, off v hv]
    rw [if_pos yes, if_pos flipped, ← pow_add, Nat.add_comm]
    exact pow_le_pow_of_le_one pos warm (flip_cost G side x)
  · rw [if_neg yes, mul_zero]
    split <;> positivity

/-- If these two positive pinned weights implement the two entries of an
m-fold bond to a common scale, every separating cut must be large. -/
theorem separator_required (G : Network V J) (left right : Finset V) {A : ℚ} (positive : 0 < A)
    (m : ℕ) (base : A/2 ≤ sector G left right false (3/4))
    (tilt : sector G left right true (3/4) ≤ 2*A*(3/4:ℚ)^m)
    (side : V → Bool) (on : ∀ v ∈ left, side v = true) (off : ∀ v ∈ right, side v = false) :
    m ≤ cutSize G side + 4 :=
  factor_two_budget positive _ _ (separating_cut G left right side on off false (by norm_num) (by norm_num)) base tilt

theorem bounded_terminals (G : Network V J) (left right : Finset V) (apart : Disjoint left right)
    {A : ℚ} (positive : 0 < A) (m D : ℕ) (base : A/2 ≤ sector G left right false (3/4))
    (tilt : sector G left right true (3/4) ≤ 2*A*(3/4:ℚ)^m)
    (degrees : ∀ v ∈ left, (GibbsPatterns.neighbors G v).card ≤ D) :
    m ≤ left.card * D + 4 := by
  let side := fun v => decide (v ∈ left)
  have on (v) (hv : v ∈ left) : side v = true := decide_eq_true hv
  have off (v) (hv : v ∈ right) : side v = false :=
    decide_eq_false (fun inL => Finset.disjoint_left.mp apart inL hv)
  exact (separator_required G left right positive m base tilt side on off).trans
    (Nat.add_le_add_right (cut_le_area G left D degrees) 4)

end PhysicalPnp.WarmTerminal
