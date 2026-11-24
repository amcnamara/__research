import PhysicalPnp.ClauseThermalPinCover

/-! For n ≥ 4 hosts, lowering the pin limit from n to n-1 changes the
optimal exact deadline from one reading to four. -/
namespace PhysicalPnp.ClauseThermalHiddenTriple.PinCover

open UniqueProbeTranscript (Tree)

def exceptHost (i : Fin n) : Block n (n-1) :=
  ⟨Finset.univ.erase i, by simp [Finset.card_erase_of_mem]⟩

def fourBlocks (width : 4 ≤ n) : List (Block n (n-1)) :=
  (List.finRange 4).map (fun i => exceptHost ((Fin.castLEEmb width) i))

theorem four_blocks_cover (width : 4 ≤ n) : covers (fourBlocks width) := by
  intro T
  let candidates := (Finset.univ : Finset (Fin 4)).map (Fin.castLEEmb width)
  have missing : ¬candidates ⊆ T.val := by
    intro included
    have smaller := Finset.card_le_card included
    have size := Finset.mem_powersetCard_univ.mp T.property
    simp [candidates, size] at smaller
  obtain ⟨j, hj, absent⟩ := Finset.not_subset.mp missing
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
  refine ⟨exceptHost ((Fin.castLEEmb width) i), List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩, ?_⟩
  intro u hu
  exact Finset.mem_erase.mpr ⟨fun eq => absent (eq ▸ hu), Finset.mem_univ _⟩

private theorem missing_host (width : 3 ≤ n) (s : Block n (n-1)) : ∃ i, i ∉ s.val := by
  by_contra! all
  have equal := Finset.eq_univ_of_forall all
  have size := s.property
  rw [equal, Finset.card_univ, Fintype.card_fin] at size
  omega

theorem needs_four_blocks (width : 3 ≤ n) (blocks : List (Block n (n-1))) (all : covers blocks) :
    4 ≤ blocks.length := by
  by_contra! small
  classical
  let missed (s : Block n (n-1)) := (missing_host width s).choose
  let sites := (blocks.map missed).toFinset
  have smallSet : sites.card ≤ 3 :=
    (List.toFinset_card_le _).trans (by simp only [List.length_map]; omega)
  have room : 3 ≤ (Finset.univ : Finset (Fin n)).card := by simpa using width
  obtain ⟨t, includes, _, size⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ sites) smallSet room
  let T : Triple n := ⟨t, Finset.mem_powersetCard_univ.mpr size⟩
  obtain ⟨s, appear, hit⟩ := all T
  have member : missed s ∈ sites := List.mem_toFinset.mpr (List.mem_map_of_mem appear)
  exact (missing_host width s).choose_spec (hit (includes member))

theorem missing_one_deadline (ref : Triple n) (width : 4 ≤ n) (budget : ℕ) :
    (∃ tree : Tree (Experiment n (n-1)) ℚ, agrees tree ∧
      ∀ (T : Triple n) (b : Bool), tree.cost (reading T b) ≤ budget) ↔ 4 ≤ budget := by
  rw [exact_iff_cover ref]
  constructor
  · rintro ⟨blocks, good, bound⟩
    exact (needs_four_blocks (by omega) blocks good).trans bound
  · exact fun enough => ⟨fourBlocks width, four_blocks_cover width, by simpa [fourBlocks] using enough⟩

theorem full_deadline (ref : Triple n) (budget : ℕ) :
    (∃ tree : Tree (Experiment n n) ℚ, agrees tree ∧
      ∀ (T : Triple n) (b : Bool), tree.cost (reading T b) ≤ budget) ↔ 1 ≤ budget := by
  rw [exact_iff_cover ref]
  constructor
  · rintro ⟨blocks, good, bound⟩
    obtain ⟨s, mem, _⟩ := good ref
    exact (List.length_pos_of_mem mem).trans_le bound
  · exact fun enough => ⟨[allHosts n], fun T => ⟨_, List.mem_singleton_self _, Finset.subset_univ T.val⟩, enough⟩

end PhysicalPnp.ClauseThermalHiddenTriple.PinCover
