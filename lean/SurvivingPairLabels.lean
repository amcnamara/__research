import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- Local laws for a single forbidden triple, the use of uniqueness,
   and the error-correction step once the mixing estimate is available.
   No spectral estimate or probabilistic existence claim is assumed as an axiom. -/
namespace SurvivingPairLabels

abbrev C := Fin 3

def sing (x : C) : Int := if x = 2 then -1 else 1
def diff (b x : C) : Int :=
  (if x = b then 1 else 0) - (if x = b+1 then 1 else 0)
def link (b x : C) : Int := if x = b then 2 else -1

/-- Numerators, on denominator 216. -/
def mass (a b c x y z : C) := 8 - link a x * link b y * link c z

def charge (a b c x y z : C) :=
  sing x * sing y * sing z -
  sing a * sing b * sing c * diff a x * diff b y * diff c z

theorem positive : ∀ a b c x y z : C, 0 < mass a b c x y z ↔
    ¬(x=a ∧ y=b ∧ z=c) := by decide

theorem absent : ∀ a b c : C, mass a b c a b c = 0 ∧ charge a b c a b c = 0 := by
  decide

theorem marginal : ∀ a b c x y : C,
    mass a b c x y 0 + mass a b c x y 1 + mass a b c x y 2 = 24 ∧
    charge a b c x y 0 + charge a b c x y 1 + charge a b c x y 2 =
      sing x * sing y := by decide

/-- Select one true indicator at each group. Every such selection has
    to equal the prescribed word. Even before enforcing the at-most-one
    history this leaves exactly the prescribed indicators. -/
theorem active {V : Type} (A : V → C → Prop) (target : V → C)
    (atLeast : ∀ i, ∃ a, A i a)
    (unique : ∀ z : V → C, (∀ i, A i (z i)) → z = target) :
    ∀ i a, A i a ↔ a = target i := by
  classical
  let w := fun i => Classical.choose (atLeast i)
  have hw : ∀ i, A i (w i) := fun i => Classical.choose_spec (atLeast i)
  intro i a
  constructor
  · intro ha
    let z := fun j => if j=i then a else w j
    have sub : ∀ j, A j (z j) := by
      intro j
      by_cases h : j=i
      · simpa [z,h] using ha
      · simpa [z,h] using hw j
    simpa [z] using congrFun (unique z sub) i
  · intro e
    rw [e, ← unique w hw]
    exact hw i

/-- The public threshold uses the observed maximum degree. The edge
    edits contribute at most r/8 here, the core 8*r and the two other
    neutral parts together at most 2*r plus a mixing error. -/
theorem mistake {r d count gap : ℕ} (on : Bool)
    (lo : 135*r ≤ d) (hi : d ≤ 137*r)
    (different : (4*count < d) ↔ on = false)
    (up : count ≤ (if on then 4*r else 66*r) + 11*r + gap)
    (down : (if on then 4*r else 66*r) ≤ count + 11*r + gap) :
    10*r ≤ gap := by
  cases on <;> simp at * <;> omega

open Finset

/-- A uniform mixing bound gives contraction in Hamming distance.
    Use the nonnegative part of the neutral error count minus 2*r as gap. -/
theorem correct {V : Type} [DecidableEq V] (wrong : Finset V)
    (r old : ℕ) (pos : 0 < r) (gap : V → ℕ)
    (bound : ∑ i ∈ wrong, gap i * gap i ≤ r * r * old)
    (threshold : ∀ i ∈ wrong, 10*r ≤ gap i) :
    100 * #wrong ≤ old := by
  have step : ∀ i ∈ wrong, r * r * 100 ≤ gap i * gap i := by
    intro i hi
    have h := Nat.mul_le_mul (threshold i hi) (threshold i hi)
    rw [Nat.mul_mul_mul_comm] at h
    simpa [Nat.mul_comm] using h
  have hs := (sum_le_sum step).trans bound
  rw [sum_const] at hs
  change #wrong * (r*r*100) ≤ _ at hs
  rw [Nat.mul_comm #wrong, Nat.mul_assoc (r*r)] at hs
  exact Nat.le_of_mul_le_mul_left hs (Nat.mul_pos pos pos)

/-- Fix any two group labels. Under small-set expansion, all rows of
    their closure can still be met simultaneously. Assign each row a
    distinct fresh position at which its forbidden tuple is avoided. -/
theorem pair {V I : Type} [DecidableEq V] [Finite I]
    (row : I → Finset V) (bad : I → V → C)
    (ternary : ∀ i, #(row i) = 3)
    (sparse : ∀ J : Finset I, J.Nonempty → 7 * #J < 4 * #(J.biUnion row))
    (S : Finset V) (small : #S ≤ 2) (pin : V → C) :
    ∃ w : V → C, (∀ v ∈ S, w v = pin v) ∧ ∀ i, ∃ v ∈ row i, w v ≠ bad i v := by
  classical
  let unused := fun i => row i \ S
  have hall : ∀ J : Finset I, #J ≤ #(J.biUnion unused) := by
    intro J
    by_cases h : J.Nonempty
    · obtain ⟨i,hi⟩ := h
      have pos := card_pos.mpr (show J.Nonempty from ⟨i,hi⟩)
      have ter : 3 ≤ #(J.biUnion row) := by
        rw [← ternary i]
        exact card_le_card fun v hv => mem_biUnion.mpr ⟨i,hi,hv⟩
      have shrink : J.biUnion row \ S ⊆ J.biUnion unused := by
        intro v hv
        obtain ⟨m,no⟩ := mem_sdiff.mp hv
        obtain ⟨j,hj,inrow⟩ := mem_biUnion.mp m
        exact mem_biUnion.mpr ⟨j,hj,mem_sdiff.mpr ⟨inrow,no⟩⟩
      have lift := card_le_card shrink
      have cap := card_le_card_sdiff_add_card (s:=J.biUnion row) (t:=S)
      have wide := sparse J ⟨i,hi⟩
      omega
    · simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' unused).mp hall
  let w : V → C := fun v => if h : ∃ i, f i = v then bad h.choose v + 1 else pin v
  refine ⟨w,?_,?_⟩
  · intro v hv
    have no : ¬ ∃ i, f i = v := by
      rintro ⟨i,rfl⟩
      exact (mem_sdiff.mp (hf i)).2 hv
    simp [w,no]
  · intro i
    refine ⟨f i,(mem_sdiff.mp (hf i)).1,?_⟩
    have hit : ∃ j, f j = f i := ⟨i,rfl⟩
    simp only [w,dif_pos hit,inj hit.choose_spec]
    exact (show ∀ a : C, a+1 ≠ a by decide) _

#print axioms pair
#print axioms positive
#print axioms absent
#print axioms marginal
#print axioms active
#print axioms mistake
#print axioms correct

end SurvivingPairLabels
