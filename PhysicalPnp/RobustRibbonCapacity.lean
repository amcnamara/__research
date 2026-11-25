import PhysicalPnp.RobustRibbonSignals
import PhysicalPnp.HistoryBoundaryCodeCapacity

/-! Independently written half-intervals and their exact equality capacity.
The upper bound allows arbitrary continuous traces. Rational triangular
signals attain it. Success means every ribbon in the bank has a robust zero. -/

namespace PhysicalPnp.RobustRibbon

open CubeFaceZero
open HistoryBoundaryCodeCapacity (Cells Separated capacity)

/-- A data half, a request half and a continuous joining trace that agrees
with each on its own closed interval. -/
structure Bank (A : Type) (p : ℕ) where
  left : A → Fin p → Interval → ℝ
  right : A → Fin p → Interval → ℝ
  trace : A → A → Fin p → Interval → ℝ
  continuous : ∀ a b i, Continuous (trace a b i)
  first : ∀ a b i t, t.val ≤ 1/2 → trace a b i t = left a i t
  last : ∀ a b i t, 1/2 ≤ t.val → trace a b i t = right b i t

def Bank.Accepts (D : Bank A p) (a b : A) : Prop := ∀ i, Robust 1 (field (D.trace a b i))

private def low (x : ℝ) := x ≤ -1
private def high (x : ℝ) := 1 ≤ x

private noncomputable def profile (half : Interval → Prop) (path : Fin p → Interval → ℝ) : Cells (p+p) := by
  classical
  exact Finset.univ.filter (Fin.addCases (fun i => ∃ t, half t ∧ low (path i t))
    (fun i => ∃ t, half t ∧ high (path i t)))

private theorem split_test (D : Bank A p) (a b : A) (i : Fin p) (test : ℝ → Prop) :
    (∃ t, test (D.trace a b i t)) ↔
      (∃ t : Interval, t.val ≤ 1/2 ∧ test (D.left a i t)) ∨
      (∃ t : Interval, 1/2 ≤ t.val ∧ test (D.right b i t)) := by
  constructor
  · rintro ⟨t, ht⟩
    rcases le_total t.val (1/2) with before | after
    · exact Or.inl ⟨t, before, D.first a b i t before ▸ ht⟩
    · exact Or.inr ⟨t, after, D.last a b i t after ▸ ht⟩
  · rintro (⟨t, ht, yes⟩ | ⟨t, ht, yes⟩)
    · exact ⟨t, (D.first a b i t ht).symm ▸ yes⟩
    · exact ⟨t, (D.last a b i t ht).symm ▸ yes⟩

private theorem accepts_iff (D : Bank A p) (a b : A) :
    D.Accepts a b ↔ profile (fun t => t.val ≤ 1/2) (D.left a) ∪
      profile (fun t => 1/2 ≤ t.val) (D.right b) = Finset.univ := by
  classical
  have atSlot (i : Fin p) : Robust 1 (field (D.trace a b i)) ↔
      (i.castAdd p ∈ profile (fun t => t.val ≤ 1/2) (D.left a) ∪
        profile (fun t => 1/2 ≤ t.val) (D.right b)) ∧
      (Fin.natAdd p i ∈ profile (fun t => t.val ≤ 1/2) (D.left a) ∪
        profile (fun t => 1/2 ≤ t.val) (D.right b)) := by
    rw [robust_iff _ (D.continuous a b i) zero_le_one le_rfl]
    simpa only [profile, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.addCases_left, Fin.addCases_right, low, high] using
        and_congr (split_test D a b i low) (split_test D a b i high)
  rw [Finset.eq_univ_iff_forall]
  constructor
  · intro all j
    exact Fin.addCases (fun i => ((atSlot i).mp (all i)).1)
      (fun i => ((atSlot i).mp (all i)).2) j
  · exact fun all i => (atSlot i).mpr ⟨all _, all _⟩

/-- Physical implementation with sign pulses at four public knots. -/
def pulseBank (L R : A → Cells (p+p)) : Bank A p where
  left a i := signal (decide (i.castAdd p ∈ L a)) (decide (Fin.natAdd p i ∈ L a)) false false
  right b i := signal false false (decide (i.castAdd p ∈ R b)) (decide (Fin.natAdd p i ∈ R b))
  trace a b i := signal (decide (i.castAdd p ∈ L a)) (decide (Fin.natAdd p i ∈ L a))
    (decide (i.castAdd p ∈ R b)) (decide (Fin.natAdd p i ∈ R b))
  continuous _ _ _ := continuous_signal ..
  first _ _ _ t := (separate_halves _ _ _ _ t).1
  last _ _ _ t := (separate_halves _ _ _ _ t).2

theorem pulse_accepts (L R : A → Cells (p+p)) (a b : A) :
    (pulseBank L R).Accepts a b ↔ L a ∪ R b = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  have pair (i : Fin p) : Robust 1 (field ((pulseBank L R).trace a b i)) ↔
      (i.castAdd p ∈ L a ∪ R b) ∧ (Fin.natAdd p i ∈ L a ∪ R b) := by
    simpa only [pulseBank, decide_eq_true_eq, Finset.mem_union] using
      signal_robust (decide (i.castAdd p ∈ L a)) (decide (Fin.natAdd p i ∈ L a))
        (decide (i.castAdd p ∈ R b)) (decide (Fin.natAdd p i ∈ R b))
  constructor
  · intro all j
    exact Fin.addCases (fun i => ((pair i).mp (all i)).1) (fun i => ((pair i).mp (all i)).2) j
  · exact fun all i => (pair i).mpr ⟨all _, all _⟩

theorem equality_capacity (A : Type) [Fintype A] (p : ℕ) :
    (∃ D : Bank A p, ∀ a b, D.Accepts a b ↔ a = b) ↔ Fintype.card A ≤ (2*p).choose p := by
  classical
  have cap : capacity (p+p) = (2*p).choose p := by
    rw [HistoryBoundaryCodeCapacity.capacity, show (p+p)/2=p by omega, two_mul]
  rw [← cap, ← HistoryBoundaryCodeCapacity.capacity_iff]
  constructor
  · rintro ⟨D, equality⟩
    let L a := profile (fun t => t.val ≤ 1/2) (D.left a)
    let R a := profile (fun t => 1/2 ≤ t.val) (D.right a)
    refine ⟨L, (HistoryBoundaryCodeCapacity.universal_iff _).mpr ?_⟩
    intro a b included
    have own : L a ∪ R a = Finset.univ := (accepts_iff D a a).mp ((equality a a).mpr rfl)
    have both : L b ∪ R a = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      exact Finset.union_subset_union_left (t:=R a) included ((Finset.eq_univ_iff_forall.mp own) i)
    exact ((equality b a).mp ((accepts_iff D b a).mpr both)).symm
  · rintro ⟨code, universal⟩
    have sep := (HistoryBoundaryCodeCapacity.universal_iff code).mp universal
    refine ⟨pulseBank code (fun a => (code a)ᶜ), fun a b => ?_⟩
    rw [pulse_accepts]
    constructor
    · intro all
      apply (sep b a ?_).symm
      intro i hi
      have := (Finset.eq_univ_iff_forall.mp all) i
      simpa only [Finset.mem_union, Finset.mem_compl, hi, not_true_eq_false, or_false] using this
    · rintro rfl
      exact Finset.union_compl _

end PhysicalPnp.RobustRibbon
