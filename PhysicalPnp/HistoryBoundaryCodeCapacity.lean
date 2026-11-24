import PhysicalPnp.HistoryBoundaryOrderedLift
import PhysicalPnp.ClauseTriplePins
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Fintype.EquivFin

/-!
# Binary coordinates for a universal monotone local code

Choose one code before specifying the Boolean observation or the three-cell
transition table. The supports of distinct codewords must be incomparable.
Any such code works by testing for inclusion and taking unions. Sperner's
theorem then gives the exact coordinate count. Its capacity bound is from
E. Sperner, *Ein Satz über Untermengen einer endlichen Menge* (1928).
<https://doi.org/10.1007/BF01171114>

The resource measured here is binary coordinates per cell. Arbitrary finite
lookup tables are allowed, with correctness required on the chosen codewords.
-/

namespace PhysicalPnp.HistoryBoundaryCodeCapacity

abbrev Cells (b : ℕ) := Finset (Fin b)

def Upward {b : ℕ} (read : Cells b → Bool) : Prop :=
  ∀ ⦃x y⦄, x ⊆ y → read x = true → read y = true

def Increasing {b : ℕ} (step : Rule (Cells b)) : Prop :=
  ∀ ⦃l m r l' m' r'⦄, l ⊆ l' → m ⊆ m' → r ⊆ r' → step l m r ⊆ step l' m' r'

def Separated {S : Type} {b : ℕ} (code : S → Cells b) : Prop :=
  ∀ i j, code i ⊆ code j → i = j

def AllReads {S : Type} {b : ℕ} (code : S → Cells b) : Prop :=
  ∀ f : S → Bool, ∃ read : Cells b → Bool, Upward read ∧ ∀ s, read (code s) = f s

def Universal {S : Type} {b : ℕ} (code : S → Cells b) : Prop :=
  AllReads code ∧ ∀ R : Rule S, ∃ step : Rule (Cells b), Increasing step ∧
    ∀ l m r, step (code l) (code m) (code r) = code (R l m r)

variable {S : Type} {b : ℕ}

/-- The observation accepting only one specified state rules out any larger codeword. -/
theorem separated_of_reads (code : S → Cells b) (all : AllReads code) : Separated code := by
  classical
  intro i j sub
  obtain ⟨read, up, agrees⟩ := all (fun s => decide (s = i))
  have yes : read (code i) = true := by simp [agrees]
  have both := up sub yes
  rw [agrees] at both
  exact (of_decide_eq_true both).symm

/-- All states whose required positive coordinates occur in the input. -/
def below [Fintype S] (code : S → Cells b) (input : Cells b) : Finset S :=
  Finset.univ.filter (fun s => code s ⊆ input)

theorem below_mono [Fintype S] (code : S → Cells b) {x y : Cells b} (sub : x ⊆ y) :
    below code x ⊆ below code y := by
  intro s hs
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, (Finset.mem_filter.mp hs).2.trans sub⟩

theorem below_encoded [Fintype S] [DecidableEq S] (code : S → Cells b)
    (sep : Separated code) (s : S) : below code (code s) = {s} := by
  ext t
  simp only [below, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨sep t s, fun h => h ▸ Finset.Subset.rfl⟩

def read [Fintype S] (code : S → Cells b) (f : S → Bool) (x : Cells b) : Bool :=
  HistoryBoundaryOrderedLift.observe f (below code x)

theorem upward_read [Fintype S] (code : S → Cells b) (f : S → Bool) : Upward (read code f) := by
  intro x y sub h
  exact HistoryBoundaryOrderedLift.ordered_read f (below_mono code sub) h

theorem read_encoded [Fintype S] (code : S → Cells b) (sep : Separated code)
    (f : S → Bool) (s : S) : read code f (code s) = f s := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp [read, HistoryBoundaryOrderedLift.observed, below_encoded code sep]

/-- Emit a coordinate if a compatible triple has that coordinate in its output. -/
def transition [Fintype S] [DecidableEq S] (code : S → Cells b) (R : Rule S)
    (l m r : Cells b) : Cells b :=
  (HistoryBoundaryOrderedLift.step R (below code l) (below code m) (below code r)).biUnion code

theorem increasing_transition [Fintype S] [DecidableEq S] (code : S → Cells b) (R : Rule S) :
    Increasing (transition code R) := by
  intro l m r l' m' r' hl hm hr j hj
  obtain ⟨s, possible, emits⟩ := Finset.mem_biUnion.mp hj
  exact Finset.mem_biUnion.mpr ⟨s, HistoryBoundaryOrderedLift.ordered_step R
    (below_mono code hl) (below_mono code hm) (below_mono code hr) possible, emits⟩

theorem transition_encoded [Fintype S] [DecidableEq S] (code : S → Cells b)
    (sep : Separated code) (R : Rule S) (l m r : S) :
    transition code R (code l) (code m) (code r) = code (R l m r) := by
  simp [transition, below_encoded code sep, HistoryBoundaryOrderedLift.step]

theorem encoded_evolution [Fintype S] [DecidableEq S] (code : S → Cells b)
    (sep : Separated code) (R : Rule S) (row : ℤ → S) (t : ℕ) (i : ℤ) :
    evolve (transition code R) (fun j => code (row j)) t i = code (evolve R row t i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih => simp only [evolve, tickLine, ih, transition_encoded code sep]

/-- Universality of the full local dynamics already follows from universality of readout. -/
theorem universal_iff [Fintype S] (code : S → Cells b) : Universal code ↔ Separated code := by
  classical
  refine ⟨fun h => separated_of_reads code h.1, fun sep => ⟨?_, ?_⟩⟩
  · exact fun f => ⟨read code f, upward_read code f, read_encoded code sep f⟩
  · exact fun R => ⟨transition code R, increasing_transition code R, transition_encoded code sep R⟩

def capacity (b : ℕ) : ℕ := b.choose (b / 2)

private def positionIndex {q b : ℕ} (fits : q ≤ capacity b) (s : Fin q) :
    Fin (ClauseTriplePins.positions b (b / 2)).length :=
  ⟨s.val, by simpa [capacity] using s.isLt.trans_le fits⟩

/-- An executable code for numbered states, using the first distinct middle-layer supports. -/
def layout {q b : ℕ} (fits : q ≤ capacity b) (s : Fin q) : Cells b :=
  ((ClauseTriplePins.positions b (b / 2)).get (positionIndex fits s)).val

theorem layout_universal {q b : ℕ} (fits : q ≤ capacity b) : Universal (layout fits) := by
  refine (universal_iff _).mpr ?_
  intro i j sub
  have size (s : Fin q) : (layout fits s).card = b / 2 :=
    ((ClauseTriplePins.positions b (b / 2)).get (positionIndex fits s)).property
  have equal := Finset.eq_of_subset_of_card_le sub (by rw [size, size])
  have indices := (ClauseTriplePins.positions_nodup b (b / 2)).get_inj_iff.mp (Subtype.ext equal)
  exact Fin.ext (congrArg (fun k : Fin (ClauseTriplePins.positions b (b / 2)).length => k.val) indices)

theorem capacity_iff (S : Type) [Fintype S] (b : ℕ) :
    (∃ code : S → Cells b, Universal code) ↔ Fintype.card S ≤ capacity b := by
  classical
  constructor
  · rintro ⟨code, good⟩
    have sep := (universal_iff code).mp good
    have inj : Function.Injective code := fun i j same => sep i j same.le
    let family := Finset.univ.image code
    have anti : IsAntichain (· ⊆ ·) family.toSet := by
      intro x hx y hy different sub
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      exact different (congrArg code (sep i j sub))
    simpa [family, Finset.card_image_of_injective _ inj, capacity] using anti.sperner
  · intro fits
    let middle := (Finset.univ : Cells b).powersetCard (b / 2)
    have enough : Fintype.card S ≤ middle.card := by simpa [middle, capacity] using fits
    obtain ⟨code, inside⟩ := Function.Embedding.exists_of_card_le_finset enough
    have size (s : S) : (code s).card = b / 2 :=
      (Finset.mem_powersetCard.mp (inside ⟨s, rfl⟩)).2
    refine ⟨code, (universal_iff code).mpr (fun i j sub => code.injective ?_)⟩
    exact Finset.eq_of_subset_of_card_le sub (by rw [size, size])

theorem capacity_mono : Monotone capacity := by
  intro a b h
  exact (Nat.choose_le_choose (a / 2) h).trans (Nat.choose_le_middle _ _)

private theorem eventually_fits (q : ℕ) : ∃ b, q ≤ capacity b :=
  ⟨q, by simpa [capacity] using Nat.choose_le_middle 1 q⟩

/-- The least binary cell width that realizes all readouts and transition tables. -/
def coordinates (q : ℕ) : ℕ := Nat.find (eventually_fits q)

theorem coordinates_le (q b : ℕ) : coordinates q ≤ b ↔ q ≤ capacity b :=
  ⟨fun h => (Nat.find_spec (eventually_fits q)).trans (capacity_mono h),
    fun h => Nat.find_min' (eventually_fits q) h⟩

theorem universal_coordinates (q b : ℕ) :
    (∃ code : Fin q → Cells b, Universal code) ↔ coordinates q ≤ b := by
  rw [capacity_iff, Fintype.card_fin, coordinates_le]

private theorem threshold (q b : ℕ) (low : capacity b < q) (high : q ≤ capacity (b + 1)) :
    coordinates q = b + 1 := by
  have above := mt (coordinates_le q b).mp (Nat.not_le.mpr low)
  have fits := (coordinates_le q (b + 1)).mpr high
  omega

theorem hundred_states : coordinates 100 = 9 := by
  apply threshold 100 8 <;> decide

/-- Supporting all readouts of a 100-bit logical cell costs four extra binary coordinates. -/
theorem hundred_bits : coordinates (2 ^ 100) = 104 := by
  apply threshold (2 ^ 100) 103 <;> rw [capacity, Nat.choose_eq_fast_choose] <;> decide

end PhysicalPnp.HistoryBoundaryCodeCapacity
