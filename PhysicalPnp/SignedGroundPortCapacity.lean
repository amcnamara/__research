import PhysicalPnp.SignedGroundMedian

/-! How many pins are required to make a faithful visible choice relation
attractive? This lower bound allows arbitrary hidden spins, bond strengths
and unary fields. The ports expose individual bits in arbitrary local frames. -/

namespace PhysicalPnp.SignedGroundPortCapacity

open SignedGroundMedian (Covers energy)
open SignedCut (Network)

def merge (up a b : Bool) := if up then a || b else a && b

private theorem merge_read : ∀ g a b : Bool,
    (g ^^ merge g a b) = ((g ^^ a) && (g ^^ b)) := by decide

private theorem joint_zero : ∀ g c a b : Bool,
    (g ^^ a) = false → (g ^^ b) = false → (g ^^ merge c a b) = false := by decide

theorem pair_energy [Fintype V] [Fintype E] (G : Network V E) (strength : E → ℝ)
    (field : V → Bool → ℝ) (pos : ∀ e, 0≤strength e) (pin : Fin k → V) (cover : Covers G pin)
    (x y : V → Bool) (agree : ∀ i, x (pin i) = y (pin i))
    (up : Bool) :
    energy G strength field (fun v => merge up (x v) (y v)) +
      energy G strength field (fun v => merge (!up) (x v) (y v)) ≤
      energy G strength field x + energy G strength field y := by
  have low : ∀ a b : Bool, SignedGroundMedian.lower a b b = merge false a b := by decide
  have mid : ∀ a b : Bool, SignedGroundMedian.middle a b b = b := by decide
  have high : ∀ a b : Bool, SignedGroundMedian.upper a b b = merge true a b := by decide
  have sorted := SignedGroundMedian.sort_energy G strength field pos pin cover x y y (fun i => ⟨agree i,rfl⟩)
  rw [show SignedGroundMedian.combine SignedGroundMedian.lower x y y = (fun v => merge false (x v) (y v))
      from funext (fun v => low _ _),
    show SignedGroundMedian.combine SignedGroundMedian.middle x y y = y from funext (fun v => mid (x v) (y v)),
    show SignedGroundMedian.combine SignedGroundMedian.upper x y y = (fun v => merge true (x v) (y v))
      from funext (fun v => high _ _)] at sorted
  cases up <;> simp only [Bool.not_true, Bool.not_false] <;> linarith only [sorted]

theorem merge_energy [Fintype V] [Fintype E] (G : Network V E) (strength : E → ℝ)
    (field : V → Bool → ℝ) (pos : ∀ e, 0≤strength e) (pin : Fin k → V) (cover : Covers G pin)
    (x y : V → Bool) (agree : ∀ i, x (pin i) = y (pin i))
    (A : ℝ) (floor : ∀ s, A ≤ energy G strength field s) (up : Bool) :
    energy G strength field (fun v => merge up (x v) (y v)) - A ≤
      (energy G strength field x-A) + (energy G strength field y-A) := by
  linarith only [pair_energy G strength field pos pin cover x y agree up,
    floor (fun v => merge (!up) (x v) (y v))]

def read (port : Fin b → Fin q → V) (frame : Fin b → Fin q → Bool) (s : V → Bool) (i j) :=
  frame i j ^^ s (port i j)

theorem erase_pair {a b : Fin q} (different : a ≠ b) (g : Fin q → Bool) (c : Bool)
    (ga : g a = c) (gb : g b = c) (j : Fin q) (x y : Bool)
    (hx : (g j ^^ x) = decide (a=j)) (hy : (g j ^^ y) = decide (b=j)) :
    (g j ^^ merge c x y) = false := by
  by_cases aeq : a=j
  · subst j
    rw [← ga,merge_read,hx,hy]
    simp [different.symm]
  by_cases beq : b=j
  · subst j
    rw [← gb,merge_read,hx,hy]
    simp [different]
  exact joint_zero _ _ _ _ (by simpa [aeq] using hx) (by simpa [beq] using hy)

/-- In each block select h literal labels of a single polarity, allowing
the polarity and the labels to vary between blocks. Every one of the h^b
choice words requires a different setting of the k cover spins. -/
theorem capacity [Fintype V] [Fintype E] (G : Network V E) (strength : E → ℝ)
    (field : V → Bool → ℝ) (pos : ∀ e, 0≤strength e) (pin : Fin k → V) (cover : Covers G pin)
    (port : Fin b → Fin q → V) (frame : Fin b → Fin q → Bool)
    (A δ : ℝ) (floor : ∀ s, A ≤ energy G strength field s)
    (encode : ∀ w : Fin b → Fin q, ∃ s, energy G strength field s ≤ A+δ ∧
      ∀ i j, read port frame s i j = decide (w i=j))
    (exclude : ∀ s i, (∀ j, read port frame s i j = false) → A+2*δ < energy G strength field s)
    (letter : Fin b → Fin h ↪ Fin q) (polarity : Fin b → Bool)
    (same : ∀ i j, frame i (letter i j) = polarity i) : h^b ≤ 2^k := by
  classical
  choose state cost view using encode
  let lift (u : Fin b → Fin h) := state (fun i => letter i (u i))
  let tag (u : Fin b → Fin h) (j : Fin k) := lift u (pin j)
  have inject : Function.Injective tag := by
    intro u v eq
    funext i
    by_contra distinct
    let merged := fun j => merge (polarity i) (lift u j) (lift v j)
    have zero (j : Fin q) : read port frame merged i j = false :=
      erase_pair (fun eq => distinct ((letter i).injective eq)) (frame i) (polarity i)
        (same i (u i)) (same i (v i)) j _ _ (view _ i j) (view _ i j)
    have h := merge_energy G strength field pos pin cover (lift u) (lift v)
      (fun j => congrFun eq j) A floor (polarity i)
    have bound : energy G strength field merged ≤ A+2*δ := by
      change energy G strength field merged - A ≤ _ at h
      linarith only [h, cost (fun i => letter i (u i)), cost (fun i => letter i (v i))]
    exact (not_lt_of_ge bound) (exclude merged i zero)
  simpa using Fintype.card_le_of_injective tag inject

private theorem two_equal : ∀ g : Fin 3 → Bool, ∃ a b : Fin 3, a≠b ∧ g a=g b := by decide

theorem like_polarities (frame : Fin b → Fin 3 → Bool) :
    ∃ (letter : Fin b → Fin 2 ↪ Fin 3) (polarity : Fin b → Bool),
      ∀ i j, frame i (letter i j) = polarity i := by
  choose a c neq eq using fun i => two_equal (frame i)
  let select (i : Fin b) (j : Fin 2) := if j=0 then a i else c i
  let letter (i : Fin b) : Fin 2 ↪ Fin 3 := ⟨select i,by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all [select,(neq i).symm]⟩
  have same (i : Fin b) (j : Fin 2) : frame i (letter i j) = frame i (a i) := by
    fin_cases j <;> simp [letter,select,eq i]
  exact ⟨letter,fun i => frame i (a i),same⟩

/-- With three one-hot ports, at least two point in the same direction in
every local spin frame. Thus b independent choices need at least b pins. -/
theorem trits [Fintype V] [Fintype E] (G : Network V E) (strength : E → ℝ)
    (field : V → Bool → ℝ) (pos : ∀ e, 0≤strength e) (pin : Fin k → V) (cover : Covers G pin)
    (port : Fin b → Fin 3 → V) (frame : Fin b → Fin 3 → Bool)
    (A δ : ℝ) (floor : ∀ s, A ≤ energy G strength field s)
    (encode : ∀ w : Fin b → Fin 3, ∃ s, energy G strength field s ≤ A+δ ∧
      ∀ i j, read port frame s i j = decide (w i=j))
    (exclude : ∀ s i, (∀ j, read port frame s i j=false) → A+2*δ < energy G strength field s) :
    b ≤ k := by
  obtain ⟨letter,polarity,same⟩ := like_polarities frame
  have count := capacity G strength field pos pin cover port frame A δ floor encode exclude
    letter polarity same
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp count

end PhysicalPnp.SignedGroundPortCapacity
