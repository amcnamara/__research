import PhysicalPnp.ClauseThermalHiddenTripleRaw
import PhysicalPnp.UniqueProbeTranscript

/-! Exact normalized energy measurements with up to three simultaneously
pinned sites are a restricted interface to the fully occupied CNFs. The
no instance is an actual common baseline. Every adaptive baseline path
must test all hidden triples for exact SAT decision. -/
namespace PhysicalPnp.ClauseThermalHiddenTriple

open UniqueProbeTranscript (Tree Mixture)
open ClauseThermalPinTomography (observed)

structure Query (n : ℕ) where
  pins : Finset (Fin (ClauseRegularPad.sites n))
  values : Fin (ClauseRegularPad.sites n)→Bool
  limit : pins.card≤3

def measure (T : Triple n) (b : Bool) (q : Query n) : ℚ :=
  observed (form T b) q.pins q.values

def cover (q : Query n) : Finset (Triple n) := Finset.univ.filter (fun T=>ports T⊆q.pins)

theorem at_most_one (q : Query n) : (cover q).card≤1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  have eq (k : Triple n) (hk : k∈cover q) : ports k=q.pins :=
    Finset.eq_of_subset_of_card_le (Finset.mem_filter.mp hk).2 (q.limit.trans_eq (ports_card k).symm)
  exact ports_injective ((eq i hi).trans (eq j hj).symm)

theorem same_reply (ref i : Triple n) (q : Query n) (absent : i∉cover q) :
    measure i true q=measure ref false q := by
  have miss : ¬ports i⊆q.pins := fun included=>absent (Finset.mem_filter.mpr ⟨Finset.mem_univ _,included⟩)
  exact (yes_read_of_missing i q.pins q.values miss).trans (no_read ref q.pins q.values).symm

/-- Correctness refers directly to the ordinary, equal-length serialized
files. The reader receives only the thermal response to its queries. -/
def Decides (tree : Tree (Query n) ℚ) : Prop := ∀(T : Triple n) (b : Bool),
  tree.run (measure T b)=HistoryCNF.binarySATLanguage (uniformFile T b)

theorem verdict (T : Triple n) (b : Bool) : HistoryCNF.binarySATLanguage (uniformFile T b)=b :=
  Bool.eq_iff_iff.mpr ((HistoryCNF.binarySATLanguage_correct _).trans (uniform_sat T b))

theorem exact (ref : Triple n) (tree : Tree (Query n) ℚ) (correct : Decides tree) :
    n.choose 3≤tree.cost (measure ref false) := by
  rw [←count]
  exact UniqueProbeTranscript.exact_count cover (measure ref false) (fun i=>measure i true)
    (same_reply ref) at_most_one tree ((correct ref false).trans (verdict ..))
    (fun i=>(correct i true).trans (verdict ..))

variable {S : Type*} [Fintype S]

theorem randomized (ref : Triple n) (M : Mixture S (Query n) ℚ ℝ)
    (no : M.accept (measure ref false)≤1/3) (yes : ∀i,2/3≤M.accept (measure i true)) :
    (n.choose 3:ℝ)/3≤M.expected (measure ref false) := by
  rw [←count]
  exact UniqueProbeTranscript.mixed_count cover _ _ (same_reply ref) at_most_one M no yes

theorem worst (ref : Triple n) (M : Mixture S (Query n) ℚ ℝ)
    (no : M.accept (measure ref false)≤1/3) (yes : ∀i,2/3≤M.accept (measure i true))
    (cap : ℕ) (bounded : ∀s,(M.tree s).cost (measure ref false)≤cap) : n.choose 3≤2*cap := by
  rw [←count]
  exact UniqueProbeTranscript.worst_count cover _ _ (same_reply ref) at_most_one M no yes cap bounded

theorem supported_worst (ref : Triple n) (M : Mixture S (Query n) ℚ ℝ)
    (no : M.accept (measure ref false)≤1/3) (yes : ∀i,2/3≤M.accept (measure i true))
    (cap : ℕ) (bounded : ∀s,0<M.weight s → (M.tree s).cost (measure ref false)≤cap) : n.choose 3≤2*cap := by
  rw [←count]
  exact UniqueProbeTranscript.supported_worst_count cover _ _ (same_reply ref) at_most_one M no yes cap bounded

theorem hundred : (Nat.choose 100 3=161700) ∧ bitLength 100=93017 ∧ ClauseRegularPad.sites 100=900 := by
  constructor
  · decide
  · constructor
    · have width : Nat.size 900=10 := Nat.le_antisymm (Nat.size_le.mpr (by norm_num))
        (Nat.succ_le_of_lt (Nat.lt_size.mpr (show 2^9≤900 by norm_num)))
      norm_num [bitLength,ClauseRegularPad.sites,width]
    · rfl

end PhysicalPnp.ClauseThermalHiddenTriple
