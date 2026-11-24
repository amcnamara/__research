import PhysicalPnp.ClauseFrontierCapacity
import PhysicalPnp.ClauseFrontierTransversal
import PhysicalPnp.ClauseFrontierPins

/-! Find one public subcube on which every surviving row of every alternative
is narrow. Long clauses may have arbitrary width, signs and overlaps; only
the number of clause occurrences enters the two counting hypotheses. -/
namespace PhysicalPnp.ClauseFrontier

open Std.Sat
abbrev Grid (t b : ℕ) := Fin t × Fin b

private noncomputable def sample (w : ℕ) (s : Finset α) : Finset α :=
  (Finset.exists_subset_card_eq (s := s) (min_le_right w s.card)).choose

private theorem sample_sub (w : ℕ) (s : Finset α) : sample w s ⊆ s :=
  (Finset.exists_subset_card_eq (s := s) (min_le_right w s.card)).choose_spec.1

private theorem sample_card (w : ℕ) (s : Finset α) : (sample w s).card = min w s.card :=
  (Finset.exists_subset_card_eq (s := s) (min_le_right w s.card)).choose_spec.2

def graph (h : Fin t → Fin b) : Finset (Grid t b) :=
  Finset.univ.image fun i => (i,h i)

theorem graph_card (h : Fin t → Fin b) : (graph h).card = t := by
  rw [graph,Finset.card_image_of_injective _ (fun i j eq => congrArg Prod.fst eq)]
  simp

@[simp] theorem mem_graph (h : Fin t → Fin b) (a : Grid t b) : a ∈ graph h ↔ h a.1 = a.2 := by
  obtain ⟨u,v⟩ := a
  simp [graph]

theorem narrow_restriction (fs : List (CNF (Grid t b))) (w k : ℕ) (positive : 0 < k)
    (fits : k ≤ t) (alphabet : 0 < b) (fewSets : fs.flatten.length * w^k < b^k)
    (fewWide : fs.flatten.length < 2^(w-k)) :
    ∃ (p : Finset (Grid t b)) (base : Grid t b → Bool),
      p.card = t ∧ ∀ F ∈ fs, thinOn F p base k := by
  classical
  let supports := fs.flatten.map (fun c => sample w (scope c))
  have bound (s) (mem : s ∈ supports) : s.card ≤ w := by
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp mem
    exact (sample_card w _).trans_le (min_le_left ..)
  obtain ⟨h,small⟩ := transversal_exists supports bound positive fits alphabet (by simpa only [supports,List.length_map] using fewSets)
  let p := graph h
  have narrow (c) (mem : c ∈ fs.flatten) : (sample w (scope c) ∩ p).card < k := by
    have eq : sample w (scope c) ∩ p = (sample w (scope c)).filter (fun a => h a.1=a.2) := by
      ext a
      simp [p]
    rw [eq]
    exact small _ (List.mem_map.mpr ⟨c,mem,rfl⟩)
  let long := fs.flatten.filter (fun c => decide (w < (scope c).card))
  have outside (c) (mem : c ∈ long) : w-k ≤ (ClauseFrontierPins.outside c p).card := by
    obtain ⟨hc,wide⟩ := List.mem_filter.mp mem
    have longRow := of_decide_eq_true wide
    have sz := Finset.card_sdiff_add_card_inter (sample w (scope c)) p
    rw [sample_card,min_eq_left longRow.le] at sz
    have inner := narrow _ hc
    have sub : sample w (scope c) \ p ⊆ scope c \ p := by
      intro a ha
      exact Finset.mem_sdiff.mpr ⟨sample_sub _ _ (Finset.mem_sdiff.mp ha).1,(Finset.mem_sdiff.mp ha).2⟩
    exact (show w-k ≤ (sample w (scope c) \ p).card by omega).trans (Finset.card_le_card sub)
  obtain ⟨base,hit⟩ := ClauseFrontierPins.exists_pinning long p (w-k)
    ((List.length_filter_le ..).trans_lt fewWide) outside
  refine ⟨p,base,graph_card h,?_⟩
  intro F source c mem
  have hc := List.mem_flatten.mpr ⟨F,source,mem⟩
  by_cases wide : w < (scope c).card
  · exact Or.inl (hit c (List.mem_filter.mpr ⟨hc,decide_eq_true wide⟩))
  · have allNames : sample w (scope c) = scope c :=
      Finset.eq_of_subset_of_card_le (sample_sub ..) (by rw [sample_card,min_eq_right (by omega)])
    exact Or.inr (allNames ▸ (narrow c hc).le)

theorem unrestricted_capacity (fs : List (CNF (Grid (k*t) b))) (w : ℕ) (positive : 0 < k)
    (blocks : 0 < t) (alphabet : 0 < b) (fewSets : fs.flatten.length * w^k < b^k)
    (fewWide : fs.flatten.length < 2^(w-k)) (test : (Grid (k*t) b → Bool) → Bool)
    (toggle : ∀ x i, test (flip i x) = !test x) (exactUnion : ∀ x, fs.any (CNF.eval x) = test x) :
    2^(k*t) ≤ 2 * fs.length * (2^k-1)^t := by
  have fits : k ≤ k*t := Nat.le_mul_of_pos_right k blocks
  obtain ⟨p,base,sz,narrow⟩ := narrow_restriction fs w k positive fits alphabet fewSets fewWide
  exact cover_capacity fs p base k t positive blocks sz narrow test toggle exactUnion

end PhysicalPnp.ClauseFrontier
