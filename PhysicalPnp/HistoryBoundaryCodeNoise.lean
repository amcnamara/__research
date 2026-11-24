import PhysicalPnp.HistoryBoundaryCodeCapacity

/-!
# Monotone local codes with bounded adversarial coordinate errors

Each received cell can have up to `e` spurious on-coordinates and up to `s`
missing on-coordinates. The exact separation condition is that each codeword
have at least `e + s + 1` coordinates absent from every other particular
codeword. In the terminology of Stinson and Wei, this is a
`(1, 1; e + s + 1)`-cover-free family.
[Generalized cover-free families](https://doi.org/10.1016/S0012-365X(03)00287-5)

The decoder and local rule use positive evidence. Each update restores the
entire clean output before the next perturbation. The errors can vary across
sites and times, and can depend on the previous observations.
-/

namespace PhysicalPnp.HistoryBoundaryCodeNoise

open HistoryBoundaryCodeCapacity (Cells Upward Increasing)

variable {S : Type} {b : ℕ}

def directed (x y : Cells b) : ℕ := (x \ y).card

def Received (e s : ℕ) (sent observed : Cells b) : Prop :=
  directed sent observed ≤ s ∧ directed observed sent ≤ e

def Distance (code : S → Cells b) (e s : ℕ) : Prop :=
  ∀ i j, i ≠ j → e + s < directed (code i) (code j)

theorem directed_triangle (x y z : Cells b) :
    directed x z ≤ directed x y + directed y z := by
  apply (Finset.card_le_card ?_).trans (Finset.card_union_le (x \ y) (y \ z))
  intro k mem
  obtain ⟨hx, hz⟩ := Finset.mem_sdiff.mp mem
  by_cases hy : k ∈ y
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hy, hz⟩)
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hy⟩)

/-- Exactly when errors can make the first received word a subset of the second. -/
theorem ordered_receipts_iff (e s : ℕ) (a b : Cells b) :
    (∃ x y, Received e s a x ∧ Received e s b y ∧ x ⊆ y) ↔ directed a b ≤ e + s := by
  constructor
  · rintro ⟨x, y, rx, ry, sub⟩
    have mono : directed x b ≤ directed y b :=
      Finset.card_le_card (Finset.sdiff_subset_sdiff sub Finset.Subset.rfl)
    rw [Nat.add_comm e s]
    exact (directed_triangle a x b).trans (Nat.add_le_add rx.1 (mono.trans ry.2))
  · intro bound
    let diff := a \ b
    obtain ⟨drop, part, size⟩ :=
      Finset.exists_subset_card_eq (s := diff) (min_le_right s diff.card)
    have inA : drop ⊆ a := part.trans Finset.sdiff_subset
    have left : (diff \ drop).card ≤ e := by
      rw [Finset.card_sdiff part, size]
      change diff.card ≤ e + s at bound
      omega
    refine ⟨a \ drop, b ∪ (diff \ drop), ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · simp [directed, Finset.sdiff_sdiff_eq_self inA, size]
    · simp [directed, Finset.sdiff_eq_empty_iff_subset.mpr (Finset.sdiff_subset (s := a) (t := drop))]
    · simp [directed, Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_union_left (s₂ := diff \ drop))]
    · rw [directed, Finset.union_sdiff_left]
      exact (Finset.card_le_card Finset.sdiff_subset).trans left
    · intro k hk
      obtain ⟨ha, kept⟩ := Finset.mem_sdiff.mp hk
      by_cases hb : k ∈ b
      · exact Finset.mem_union_left _ hb
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨ha, hb⟩, kept⟩)

def AllReads (code : S → Cells b) (e s : ℕ) : Prop :=
  ∀ f : S → Bool, ∃ read : Cells b → Bool, Upward read ∧
    ∀ i x, Received e s (code i) x → read x = f i

def Universal (code : S → Cells b) (e s : ℕ) : Prop :=
  AllReads code e s ∧ ∀ R : Rule S, ∃ step : Rule (Cells b), Increasing step ∧
    ∀ i j k x y z, Received e s (code i) x → Received e s (code j) y → Received e s (code k) z →
      step x y z = code (R i j k)

theorem distance_of_reads (code : S → Cells b) (e s : ℕ) (reads : AllReads code e s) :
    Distance code e s := by
  classical
  intro i j different
  by_contra! close
  obtain ⟨x, y, rx, ry, sub⟩ := (ordered_receipts_iff e s (code i) (code j)).mpr close
  obtain ⟨read, up, agrees⟩ := reads (fun k => decide (i = k))
  have yes : read x = true := by simpa using agrees i x rx
  have both := up sub yes
  rw [agrees j y ry] at both
  exact different (of_decide_eq_true both)

/-- States meeting the threshold on their own positive coordinates. -/
def candidates [Fintype S] (code : S → Cells b) (s : ℕ) (x : Cells b) : Finset S :=
  Finset.univ.filter (fun i => directed (code i) x ≤ s)

theorem candidates_mono [Fintype S] (code : S → Cells b) (s : ℕ) {x y : Cells b}
    (sub : x ⊆ y) : candidates code s x ⊆ candidates code s y := by
  intro i mem
  have smaller : directed (code i) y ≤ directed (code i) x :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl sub)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, smaller.trans (Finset.mem_filter.mp mem).2⟩

theorem candidates_received [Fintype S] [DecidableEq S] (code : S → Cells b) {e s : ℕ}
    (sep : Distance code e s) (j : S) (x : Cells b) (rx : Received e s (code j) x) :
    candidates code s x = {j} := by
  ext i
  simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro passes
    by_contra different
    apply (Nat.not_le.mpr (sep i j different))
    exact (directed_triangle (code i) x (code j)).trans
      (by simpa [Nat.add_comm] using Nat.add_le_add passes rx.2)
  · rintro rfl
    exact rx.1

def read [Fintype S] (code : S → Cells b) (s : ℕ) (f : S → Bool) (x : Cells b) : Bool :=
  HistoryBoundaryOrderedLift.observe f (candidates code s x)

theorem upward_read [Fintype S] (code : S → Cells b) (s : ℕ) (f : S → Bool) :
    Upward (read code s f) := by
  intro x y sub yes
  exact HistoryBoundaryOrderedLift.ordered_read f (candidates_mono code s sub) yes

theorem read_received [Fintype S] (code : S → Cells b) {e s : ℕ} (sep : Distance code e s)
    (f : S → Bool) (i : S) (x : Cells b) (rx : Received e s (code i) x) :
    read code s f x = f i := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp [read, HistoryBoundaryOrderedLift.observed, candidates_received code sep i x rx]

theorem reads_iff [Fintype S] (code : S → Cells b) (e s : ℕ) :
    AllReads code e s ↔ Distance code e s :=
  ⟨distance_of_reads code e s, fun h f => ⟨read code s f, upward_read code s f, read_received code h f⟩⟩

end PhysicalPnp.HistoryBoundaryCodeNoise
