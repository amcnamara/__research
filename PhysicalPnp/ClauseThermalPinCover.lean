import PhysicalPnp.ClauseThermalHiddenTripleSharp

/-! On the hidden-triple SAT files, the optimal exact number of thermal
readings with a pin budget is the size of a smallest covering design.
The lower bound permits auxiliary sites, arbitrary pin values and adaptivity.
An attaining reader pins only host sites to false in a predetermined order. -/
namespace PhysicalPnp.ClauseThermalHiddenTriple.PinCover

open ClauseThermalPinTomography (observed)
open UniqueProbeTranscript (Tree)

abbrev Block (n k : ℕ) := {s : Finset (Fin n) // s.card ≤ k}

structure Experiment (n k : ℕ) where
  pins : Finset (Fin (ClauseRegularPad.sites n))
  values : Fin (ClauseRegularPad.sites n) → Bool
  limit : pins.card ≤ k

def reading (T : Triple n) (b : Bool) (q : Experiment n k) : ℚ :=
  observed (form T b) q.pins q.values

def agrees (tree : Tree (Experiment n k) ℚ) : Prop :=
  ∀ (T : Triple n) (b : Bool), tree.run (reading T b) = HistoryCNF.binarySATLanguage (uniformFile T b)

def covers (blocks : List (Block n k)) : Prop :=
  ∀ T : Triple n, ∃ s ∈ blocks, T.val ⊆ s.val

private def tested (q : Experiment n k) : Finset (Triple n) :=
  Finset.univ.filter (fun T => ports T ⊆ q.pins)

private theorem outside (ref i : Triple n) (q : Experiment n k) (absent : i ∉ tested q) :
    reading i true q = reading ref false q := by
  have miss : ¬ports i ⊆ q.pins := fun h => absent (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  exact (yes_read_of_missing i q.pins q.values miss).trans (no_read ref q.pins q.values).symm

private def hosts (q : Experiment n k) : Block n k := by
  let s := Finset.univ.filter (fun i => ClauseRegularPad.data n i ∈ q.pins)
  refine ⟨s, le_trans ?_ q.limit⟩
  exact Finset.card_le_card_of_injOn (ClauseRegularPad.data n)
    (fun _ h => (Finset.mem_filter.mp h).2) (ClauseRegularPad.data n).injective.injOn

/-- Project the actual negative transcript of any exact reader onto host sites. -/
theorem design_from_reader (ref : Triple n) (tree : Tree (Experiment n k) ℚ) (correct : agrees tree) :
    ∃ blocks : List (Block n k), covers blocks ∧ blocks.length = tree.cost (reading ref false) := by
  refine ⟨(tree.trace (reading ref false)).map (fun p => hosts p.1), ?_, by simp [Tree.cost]⟩
  intro i
  have opposite : tree.run (reading i true) ≠ tree.run (reading ref false) := by
    rw [correct i true, correct ref false, verdict, verdict]
    decide
  obtain ⟨p, mem, hit⟩ := UniqueProbeTranscript.must_hit tested (reading ref false)
    (fun j => reading j true) (outside ref) tree i opposite
  refine ⟨hosts p.1, List.mem_map_of_mem (f := fun u => hosts u.1) mem, ?_⟩
  intro a ha
  change a ∈ Finset.univ.filter _
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hit).2
    (Finset.mem_map.mpr ⟨a, ha, rfl⟩)⟩

def mount (s : Block n k) : Experiment n k :=
  ⟨s.val.map (ClauseRegularPad.data n), fun _ => false, (Finset.card_map _).le.trans s.property⟩

private def detect (s : Block n k) (r : ℚ) :=
  decide (baseline (mount s).pins (mount s).values + 1/2 ≤ r)

private theorem check_no (ref : Triple n) (s : Block n k) :
    detect s (reading ref false (mount s)) = false := by
  simp only [detect, reading, no_read, decide_eq_false_iff_not]
  linarith

private theorem check_yes (i : Triple n) (s : Block n k) :
    detect s (reading i true (mount s)) = decide (i.val ⊆ s.val) := by
  by_cases inside : i.val ⊆ s.val
  · have hp : ports i ⊆ (mount s).pins := Finset.map_subset_map.mpr inside
    have selectedAll : selected i (mount s).pins = Finset.univ :=
      Finset.filter_true_of_mem fun j _ => hp (port_mem i j)
    have value : observed (ClauseThermalPinTomography.parityFile true) Finset.univ (fun _ => false) = 2 := by
      decide +kernel
    simp only [detect, reading, response, selectedAll, inside, decide_true, decide_eq_true_eq, baseline]
    change 1 + _ + 1/2 ≤ observed _ Finset.univ (fun _ => false) + _
    rw [value]
    linarith
  · have miss : ¬ ports i ⊆ (mount s).pins := fun h => inside (Finset.map_subset_map.mp h)
    simp only [detect, reading, yes_read_of_missing i _ _ miss, inside, decide_false, decide_eq_false_iff_not]
    linarith

def scan (blocks : List (Block n k)) : Tree (Experiment n k) ℚ :=
  UniqueProbeTranscript.scan mount detect blocks

private theorem scan_yes (i : Triple n) (blocks : List (Block n k)) :
    (scan blocks).run (reading i true) = true ↔ ∃ s ∈ blocks, i.val ⊆ s.val := by
  induction blocks with
  | nil => simp [scan, UniqueProbeTranscript.scan, Tree.run]
  | cons s rest ih =>
    change (if detect s (reading i true (mount s)) then Tree.leaf true else scan rest).run _ = true ↔ _
    rw [check_yes]
    by_cases hit : i.val ⊆ s.val
    · simp [hit, Tree.run]
    · simpa [hit] using ih

theorem reader_from_design (blocks : List (Block n k)) (cover : covers blocks) :
    agrees (scan blocks) ∧ ∀ oracle, (scan blocks).cost oracle ≤ blocks.length := by
  refine ⟨?_, UniqueProbeTranscript.scan_cost mount detect blocks⟩
  intro i b
  rw [verdict]
  cases b
  · exact (UniqueProbeTranscript.scan_no mount detect blocks (reading i false) (check_no i)).1
  · exact (scan_yes i blocks).mpr (cover i)

/-- Feasibility at every deadline identifies the optimum, without assuming
an effective construction of a minimum covering design at arbitrary sizes. -/
theorem exact_iff_cover (ref : Triple n) (budget : ℕ) :
    (∃ tree : Tree (Experiment n k) ℚ, agrees tree ∧
      ∀ (i : Triple n) (b : Bool), tree.cost (reading i b) ≤ budget) ↔
    ∃ blocks : List (Block n k), covers blocks ∧ blocks.length ≤ budget := by
  constructor
  · rintro ⟨tree, correct, limit⟩
    obtain ⟨blocks, cover, size⟩ := design_from_reader ref tree correct
    exact ⟨blocks, cover, size ▸ limit ref false⟩
  · rintro ⟨blocks, cover, size⟩
    obtain ⟨correct, limit⟩ := reader_from_design blocks cover
    exact ⟨scan blocks, correct, fun _ _ => (limit _).trans size⟩

private theorem capacity (q : Experiment n k) : (tested q).card ≤ k.choose 3 := calc
  _ ≤ (q.pins.powersetCard 3).card := Finset.card_le_card_of_injOn ports
    (fun T mem => Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp mem).2, ports_card T⟩)
    ports_injective.injOn
  _ = q.pins.card.choose 3 := Finset.card_powersetCard _ _
  _ ≤ _ := Nat.choose_le_choose 3 q.limit

theorem exact_count (ref : Triple n) (tree : Tree (Experiment n k) ℚ) (correct : agrees tree) :
    n.choose 3 ≤ k.choose 3 * tree.cost (reading ref false) := by
  have allHit := UniqueProbeTranscript.all_covered tested (reading ref false) (fun j => reading j true)
    (outside ref) tree ((correct ref false).trans (verdict ..)) (fun j => (correct j true).trans (verdict ..))
  have bound := tree.coverage_bound tested (reading ref false) (k.choose 3) capacity
  rwa [allHit, Finset.card_univ, count] at bound

def allHosts (n : ℕ) : Block n n := ⟨Finset.univ, by simp⟩

theorem one_measurement (n : ℕ) :
    agrees (scan [allHosts n]) ∧ ∀ oracle, (scan [allHosts n]).cost oracle ≤ 1 := by
  apply reader_from_design
  exact fun T => ⟨_, List.mem_singleton_self _, Finset.subset_univ T.val⟩

end PhysicalPnp.ClauseThermalHiddenTriple.PinCover
