import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Basic

/-!
The equality construction in the independent review of the corrected cut.
The uniform comparisons here are on raw hash answers, after fixing the
printed input, the address test and common answers on touched rows.
-/
namespace HiddenEqualityCut

open Finset

section Tags

variable {K A : Type*}

/-- Exactly the constraints on the tag bits after extending the gates.
The active letter is a fixed target. The second part compares whole rows. -/
def permitted (x : K → A) (target : A) (a : K → Prop) :=
  (∀ i, a i → x i = target) ∧ (∀ i j, x i = x j → a i → a j)

theorem twoExtensions (x : K → A) (target : A) (a : K → Prop) :
    permitted x target a ↔ a = (fun _ => False) ∨ a = (fun i => x i = target) := by
  constructor
  · rintro ⟨safe, same⟩
    by_cases h : ∃ i, a i
    · obtain ⟨i, hi⟩ := h
      right
      funext j
      exact propext ⟨safe j, fun hj => same i j ((safe i hi).trans hj.symm) hi⟩
    · left
      funext i
      exact propext ⟨fun hi => h ⟨i, hi⟩, False.elim⟩
  · rintro (rfl | rfl)
    · exact ⟨fun _ h => h.elim, fun _ _ _ h => h⟩
    · exact ⟨fun _ h => h, fun _ _ h hi => h.symm.trans hi⟩

/-- If activation itself is a named gate, one binary implication and
one ternary implication per ordered pair also suffice. -/
theorem visibleGate (d a : K → Prop) :
    ((∀ i, a i → d i) ∧ (∀ i j, a i → d j → a j)) ↔
      a = (fun _ => False) ∨ a = d := by
  constructor
  · rintro ⟨safe, all⟩
    by_cases h : ∃ i, a i
    · obtain ⟨i, hi⟩ := h
      exact Or.inr (funext fun j => propext ⟨safe j, all i j hi⟩)
    · exact Or.inl (funext fun i => propext ⟨fun hi => h ⟨i, hi⟩, False.elim⟩)
  · rintro (rfl | rfl)
    · exact ⟨fun _ h => h.elim, fun _ _ h _ => h⟩
    · exact ⟨fun _ h => h, fun _ _ _ hj => hj⟩

end Tags

section Touched

variable {I V : Type*} [Fintype I] [Fintype V] [AddCommGroup V]

/-- Shift the target to zero. 'allowed' checks the other, fixed columns. -/
def hit (allowed : I → Prop) (x : I → V) (i : I) : Prop := allowed i ∧ x i = 0

/-- For a given orbit, at most one shift per tag can hurt agreement. -/
theorem orbitBound (x : I → V) (allowed : I → Prop) (g : (I → V) → (I → Prop) → ℤ)
    (off : ∀ z, g z (fun _ => False) = 1) (bound : ∀ z a, -1 ≤ g z a) :
    (Fintype.card V : ℤ) - 2 * Fintype.card I ≤
      ∑ r : V, g (fun i => x i - r) (hit allowed (fun i => x i - r)) := by
  classical
  let bad := univ.image x
  have size : bad.card ≤ Fintype.card I := card_image_le.trans (le_of_eq card_univ)
  calc
    _ ≤ (Fintype.card V : ℤ) - 2 * bad.card := by omega
    _ = ∑ r : V, (1 - if r ∈ bad then 2 else 0 : ℤ) := by
      rw [sum_sub_distrib, ← sum_filter]
      simp [mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro r _
      split
      · exact bound _ _
      · rename_i h
        have eq : hit allowed (fun i => x i - r) = (fun _ => False) := by
          funext i
          apply propext
          refine ⟨fun hi => h ?_, False.elim⟩
          exact mem_image.mpr ⟨i, mem_univ _, sub_eq_zero.mp hi.2⟩
        rw [eq, off]
        exact le_of_eq (sub_zero _)

variable [DecidableEq I]

/-- No enumeration over possible common pairwise comparisons. The arbitrary
correction in g may see the entire array on this group, the tags and any
parity of tags in this group. -/
theorem touched (enough : 2 * Fintype.card I ≤ Fintype.card V)
    (allowed : I → Prop) (g : (I → V) → (I → Prop) → ℤ)
    (off : ∀ d, g d (fun _ => False) = 1) (bound : ∀ d a, -1 ≤ g d a) :
    0 ≤ ∑ x : I → V, g x (hit allowed x) := by
  let val (x : I → V) := g x (hit allowed x)
  have per (x : I → V) : 0 ≤ ∑ r : V, val (fun i => x i - r) := by
    exact le_trans (by omega) (orbitBound x allowed g off bound)
  have sum := sum_nonneg (s := (univ : Finset (I → V))) (fun x _ => per x)
  have same (r : V) : ∑ x : I → V, val (fun i => x i - r) = ∑ x : I → V, val x := by
    simpa only [sub_eq_add_neg] using
      (Equiv.sum_comp (Equiv.addRight (fun _ : I => -r)) val)
  rw [sum_comm] at sum
  simp only [same, sum_const, card_univ, nsmul_eq_mul] at sum
  have pos : (0 : ℤ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  exact nonneg_of_mul_nonneg_right sum pos

variable {J W : Type*} [Fintype J] [DecidableEq J] [Fintype W] [Zero W] [DecidableEq W]

/-- The other factor is a parity of independently activated tags, each
active at exactly one letter. Omitting unqueried outside tags costs nothing. -/
theorem comparison (enough : 2 * Fintype.card I ≤ Fintype.card V)
    (outside : 2 ≤ Fintype.card W)
    (allowed : I → Prop) (g : (I → V) → (I → Prop) → ℤ)
    (off : ∀ d, g d (fun _ => False) = 1) (bound : ∀ d a, -1 ≤ g d a) :
    0 ≤ ∑ x : I → V, ∑ y : J → W, g x (hit allowed x) *
      ∏ j, (if y j = 0 then -1 else 1) := by
  let sign (w : W) : ℤ := if w = 0 then -1 else 1
  have pos : 0 ≤ ∑ w, sign w := by
    have val (w : W) : sign w = 1 - if w = 0 then 2 else 0 := by
      unfold sign
      split <;> decide
    simp_rw [val]
    rw [sum_sub_distrib]
    simp
    omega
  have factor : 0 ≤ ∑ y : J → W, ∏ j, sign (y j) := by
    rw [← Fintype.prod_sum (fun _ : J => sign)]
    exact prod_nonneg fun _ _ => pos
  simp only [← mul_sum, ← sum_mul]
  exact mul_nonneg (touched enough allowed g off bound) factor

end Touched
section Selection

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The signed product of the two Boolean characters at x and y. -/
def joint (u x y : D → Bool) : ℤ :=
  ∏ i, if u i = true ∧ x i ≠ y i then -1 else 1

theorem orthogonal (x y : D → Bool) :
    (∑ u, joint u x y) = if x = y then (Fintype.card (D → Bool) : ℤ) else 0 := by
  by_cases h : x = y
  · subst y
    simp [joint]
  · rw [if_neg h]
    let f (i : D) (b : Bool) : ℤ := if b = true ∧ x i ≠ y i then -1 else 1
    change (∑ u : D → Bool, ∏ i, f i (u i)) = 0
    rw [← Fintype.prod_sum f]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := not_forall.mp (mt funext h)
    exact prod_eq_zero (mem_univ i) (by simp [Fintype.sum_bool, f, hi])

/-- The score with no character at the empty set. There is no loss from
choosing the zero mask with its ordinary probability and replying fairly. -/
def pulse (x : D → Bool) (p : (D → Bool) → ℤ) : ℤ :=
  ∑ y, ∑ u ∈ univ.erase (fun _ : D => false), joint u x y * p y

theorem pulseFormula (x : D → Bool) (p : (D → Bool) → ℤ) :
    pulse x p = (Fintype.card (D → Bool) : ℤ) * p x - ∑ y, p y := by
  have point (y : D → Bool) :
      (∑ u ∈ univ.erase (fun _ : D => false), joint u x y * p y) =
        (if x = y then (Fintype.card (D → Bool) : ℤ) * p y else 0) - p y := by
    have add := sum_erase_add (univ : Finset (D → Bool))
      (fun u => joint u x y * p y) (mem_univ (fun _ => false))
    rw [← sum_mul (s := univ), orthogonal] at add
    have zero : joint (fun _ => false) x y = 1 := by simp [joint]
    simp only [zero, one_mul, ite_mul, zero_mul] at add
    exact eq_sub_of_add_eq add
  simp only [pulse, point, sum_sub_distrib, sum_ite_eq, mem_univ, if_true]

variable {S Ω : Type*} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype Ω]

/-- The selector can depend on the full matrix and every coin. In each
comparison only the matching outputs contribute. The supplied scores are
signed (+1 for separation), with the true and synthetic experiments using
the same tape. Pad frozen positions by ignoring y there. -/
theorem selectedGain
    (truth : Ω → (D → Bool)) (sel : Ω → S)
    (p : S → Ω → (D → Bool) → ℤ) (gain : ℤ)
    (real : gain ≤ ∑ w, p (sel w) w (truth w))
    (artificial : ∀ s, (∑ w, if sel w = s then ∑ y, p s w y else 0) ≤ 0) :
    ∃ s, (Fintype.card (D → Bool) : ℤ) * gain ≤ (Fintype.card S : ℤ) *
      ∑ w, if sel w = s then pulse (truth w) (p s w) else 0 := by
  let test (s : S) := ∑ w, if sel w = s then pulse (truth w) (p s w) else 0
  obtain ⟨a, _, best⟩ := exists_max_image univ test univ_nonempty
  refine ⟨a, ?_⟩
  have paid : (∑ w, ∑ y, p (sel w) w y) ≤ 0 := by
    have tot := sum_nonpos (s := univ) (fun s _ => artificial s)
    rw [sum_comm] at tot
    simpa only [sum_ite_eq, mem_univ, if_true] using tot
  calc
    _ ≤ (Fintype.card (D → Bool) : ℤ) * (∑ w, p (sel w) w (truth w)) -
          (∑ w, ∑ y, p (sel w) w y) :=
      le_trans (mul_le_mul_of_nonneg_left real (Int.natCast_nonneg _)) ((le_sub_self_iff _).mpr paid)
    _ = ∑ s, test s := by
      unfold test
      rw [sum_comm (s := univ (α := S)) (t := univ (α := Ω))]
      simp only [sum_ite_eq, mem_univ, if_true, pulseFormula, sum_sub_distrib, mul_sum]
    _ ≤ ∑ _s : S, test a := sum_le_sum best
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, test]

end Selection

#print axioms twoExtensions
#print axioms visibleGate
#print axioms comparison
#print axioms selectedGain

end HiddenEqualityCut
