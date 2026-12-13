import HiddenColorParityQueries

/-! Counts on an affine cell miss every frequency outside the equation span.
    The energy estimate applies on arbitrary subsets of the cube. -/
namespace AffinePinnedMatchingCounts

open ShortParity AffineProjection HiddenColorParityQueries Classical

/-- Equal evaluations of these rows imply equal gate decisions. -/
def Reads (rows : List (Mask n)) (cell : Mask n → Bool) : Prop :=
  ∀ x y, (∀ p ∈ rows, dot p x = dot p y) → cell x = cell y

theorem miss (rows : List (Mask n)) (cell : Mask n → Bool)
    (fixed : Reads rows cell) (a : Mask n) (ha : ¬ Spanned rows a) :
    cube (fun x => if cell x then spin (dot a x) else 0) = 0 := by
  obtain ⟨v,hv,flip⟩ := separation ha
  have same (x : Mask n) : cell (sx x v) = cell x := by
    apply fixed
    intro p hp
    simp [dot_right,hv p hp]
  let f := fun x => if cell x then spin (dot a x) else 0
  have step (x : Mask n) : f (sx x v) = f x * (-1) := by
    simp only [f,same,dot_right,flip,spin_xor]
    cases cell x <;> simp [spin]
  have shifted := cube_shift f v
  simp only [step,cube_scale] at shifted
  change cube f = 0
  omega

/-- The public integer mass can be arbitrary. Double both sides to allow
    a common reference of one half per point. -/
theorem count (rows : List (Mask n)) (cell : Mask n → Bool)
    (fixed : Reads rows cell) (a : Mask n) (ha : ¬ Spanned rows a)
    (d : Bool) (mass : Mask n → Int) :
    cube (fun x => if cell x then 2*mass x + density a d x else 0) =
    cube (fun x => if cell x then 2*mass x + 1 else 0) := by
  have step (x : Mask n) :
      (if cell x then 2*mass x + density a d x else 0) =
      (if cell x then 2*mass x + 1 else 0) +
      (if cell x then spin (dot a x) else 0)*spin d := by
    cases cell x <;> simp [expanded, Int.add_assoc]
  simp only [step, cube_add, cube_scale, miss rows cell fixed a ha, Int.zero_mul, Int.add_zero]

private theorem paired (x y : Mask n) :
    cube (fun z => spin (dot z y)*spin (dot x z)) =
       if y=x then 2^n else 0 := by
  have point (z : Mask n) :
      spin (dot z y)*spin (dot x z) = spin (dot (sx y x) z) := by
    rw [dot_comm z y,dot_sx,spin_xor]
  simp only [point]
  by_cases h : y=x
  · subst y
    simp only [sx_self,dot_empty,spin,Bool.false_eq_true,if_false,if_true]
    exact volume n
  · have kill : ¬ Spanned [] (sx y x) := fun e => h (eq_of_sx_empty e)
    rw [if_neg h]
    exact miss [] (fun _ => true) (fun _ _ _ => rfl) _ kill

theorem twice (f : Mask n → Int) (x : Mask n) : walsh (walsh f) x = f x * 2^n := by
  unfold walsh
  simp only [← cube_scale]
  rw [cube_swap]
  rw [←cube_spike x (fun y => f y * 2^n)]
  congr 1
  funext y
  have shift (z : Mask n) : f y * spin (dot z y) * spin (dot x z) =
      spin (dot z y) * spin (dot x z) * f y := by ac_rfl
  simp only [shift, cube_scale, paired]
  split <;> simp [Int.mul_comm]

theorem energy (f : Mask n → Int) :
    cube (fun x => walsh f x * walsh f x) = cube (fun x => f x * f x) * 2^n := by
  have step (x : Mask n) : walsh f x * walsh f x =
      cube (fun y => walsh f x * spin (dot y x) * f y) := by
    have inside (y : Mask n) : walsh f x * spin (dot y x) * f y =
        f y * spin (dot x y) * walsh f x := by
      rw [dot_comm y x]
      ac_rfl
    simp only [inside,cube_scale]
    rfl
  simp only [step]
  rw [cube_swap]
  have term (y : Mask n) :
      cube (fun x => walsh f x * spin (dot y x) * f y) = f y * f y * 2^n := by
    rw [cube_scale]
    change walsh (walsh f) y * f y = _
    rw [twice, Int.mul_right_comm]
  simp only [term,cube_scale]

theorem restrictedEnergy (f : Mask n → Int) (allow : Mask n → Bool) :
    cube (fun x => if allow x then walsh f x * walsh f x else 0) ≤
      cube (fun x => f x * f x) * 2^n := by
  let rest := fun x => if allow x then (0:Int) else walsh f x * walsh f x
  have nonneg : 0 ≤ cube rest := by
    apply cube_nonneg
    intro x
    dsimp only [rest]
    split
    · exact Int.le_refl _
    · by_cases h : 0 ≤ walsh f x
      · exact Int.mul_nonneg h h
      · have j : 0 ≤ -walsh f x := by omega
        simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using Int.mul_nonneg j j
  have join (x : Mask n) :
      (if allow x then walsh f x * walsh f x else 0) + rest x = walsh f x * walsh f x := by
    dsimp only [rest]
    cases allow x <;> simp
  rw [←energy]
  have eq := cube_add (fun x => if allow x then walsh f x * walsh f x else 0) rest
  simp only [join] at eq
  omega

#print axioms count
#print axioms energy
#print axioms restrictedEnergy
end AffinePinnedMatchingCounts
