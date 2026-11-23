import PhysicalPnp.ClauseWalshTemplate

/-! Exact size and minimality for direct Walsh expansions on the original
Boolean variables. A single positive clause supplies a separate test for
each support of cardinality at most three. -/

namespace PhysicalPnp.ClauseWalshTemplate

open LocalReferenceSpin (Formula)
open ClauseWalsh (Term Terms coeff evaluate)
open private coeff_absent from PhysicalPnp.ClauseEnergyPolynomial

theorem slots_exact (n : ℕ) : (slots n).length=1+n+n.choose 2+n.choose 3 := by
  let size (r : ℕ) := (Finset.univ : Finset (Fin n)).powersetCard r
  have classified : (slots n).toFinset=(Finset.range 4).biUnion size := by
    ext s
    simp only [List.mem_toFinset,mem_slots,Finset.mem_biUnion,Finset.mem_range,size,
      Finset.mem_powersetCard,Finset.subset_univ,true_and]
    exact ⟨fun h=>⟨s.card,by omega,rfl⟩,fun ⟨j,h,e⟩=>by omega⟩
  have disjoint : (Finset.range 4).toSet.PairwiseDisjoint size := by
    intro i _ j _ different
    apply Finset.disjoint_left.mpr
    intro s hi hj
    exact different ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2)
  rw [←List.toFinset_card_of_nodup (slots_nodup n),classified,Finset.card_biUnion disjoint]
  simp [size,Finset.card_powersetCard,Finset.sum_range_succ]

private def positive (xs : List (Fin n)) : Std.Sat.CNF.Clause (Fin n) := xs.map (fun i=>(i,true))

private theorem positive_terms (xs : List (Fin n)) : ∀ p∈ClauseWalsh.clause (positive xs),p.2=1 := by
  induction xs with
  | nil =>
    intro p h
    obtain rfl : p=(∅,1) := by simpa [positive,ClauseWalsh.clause] using h
    rfl
  | cons i xs ih =>
    intro p h
    rcases List.mem_append.mp h with h|h
    · exact ih p h
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      simpa [ClauseWalsh.polarity] using ih u hu

private theorem top_term (xs : List (Fin n)) (nd : xs.Nodup) :
    (xs.toFinset,1)∈ClauseWalsh.clause (positive xs) := by
  induction xs with
  | nil => simp [positive,ClauseWalsh.clause]
  | cons i xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    apply List.mem_append_right
    apply List.mem_map.mpr
    exact ⟨(_,1),ih tail,by simp [ClauseWalsh.toggle,fresh,ClauseWalsh.polarity]⟩

private theorem ones_coeff (source : Terms n) (s : Finset (Fin n)) (ones : ∀ p∈source,p.2=1) :
    coeff source s=((source.map Prod.fst).count s : ℤ) := by
  induction source with
  | nil => rfl
  | cons p tail ih =>
    have rest := ih (fun t hit=>ones t (List.mem_cons_of_mem _ hit))
    change (if p.1=s then p.2 else 0)+coeff tail s=_
    rw [ones p List.mem_cons_self,rest]
    by_cases same : p.1=s <;> simp [same,List.count_cons,add_comm]

/-- A raw formula consisting of the one positive clause on this support. -/
def single (s : Finset (Fin n)) : Formula n := [positive (s.sort (·≤·))]

theorem single_width (s : Finset (Fin n)) (small : s.card≤3) : ∀c∈single s,c.length≤3 := by
  intro c h
  obtain rfl : c=positive (s.sort (·≤·)) := by simpa [single] using h
  simpa [positive,Finset.length_sort] using small

theorem single_coefficient (s : Finset (Fin n)) : 0<coefficient (single s) s := by
  let xs := s.sort (·≤·)
  have top : (s,1)∈ClauseWalsh.clause (positive xs) := by
    simpa only [xs,Finset.sort_toFinset] using top_term xs (Finset.sort_nodup (·≤·) s)
  have mem : s∈(ClauseWalsh.clause (positive xs)).map Prod.fst := List.mem_map.mpr ⟨(s,1),top,rfl⟩
  have count : 0<((ClauseWalsh.clause (positive xs)).map Prod.fst).count s := List.count_pos_iff.mpr mem
  change 0<coeff (ClauseWalsh.liftScale _ (ClauseWalsh.clause (positive xs))++[]) s
  rw [List.append_nil,ClauseWalsh.coefficient_lift,ones_coeff _ _ (positive_terms xs)]
  positivity

/-- Repeated supports may carry independently chosen signed weights.
The mounted list is fixed across all width-three inputs at a given size. -/
def RepresentsAll (bank : List (Finset (Fin n))) : Prop := ∀ F : Formula n,
    (∀ c∈F,c.length≤3) → ∃ ts : Terms n, ts.map Prod.fst=bank ∧
      ∀ x,evaluate x ts=8*(EqualityChainCut.violations F x:ℤ)

theorem represents_all (n : ℕ) : RepresentsAll (slots n) :=
  fun F narrow=>⟨records F,record_supports F,exact F narrow⟩

/-- Any fixed list of original-spin characters which recovers the full
energy for every width-three instance must include every one of our slots.
The coefficients may be chosen afresh, without an algorithm, for each
formula. Evaluating against every assignment is essential here. -/
theorem necessary (bank : List (Finset (Fin n))) (all : RepresentsAll bank) : ∀ s∈slots n,s∈bank := by
  intro s hs
  have narrow := single_width s ((mem_slots s).mp hs)
  obtain ⟨ts,keys,realizes⟩ := all (single s) narrow
  have same : coeff ts s=coefficient (single s) s :=
    (ClauseWalsh.coefficients_unique ts (records (single s))
      (fun x=>(realizes x).trans (exact (single s) narrow x).symm) s).trans (record_coeff _ narrow s)
  by_contra missing
  have zero : coeff ts s=0 := coeff_absent ts s (by rwa [keys])
  have pos := single_coefficient s
  omega

theorem necessary_length (bank : List (Finset (Fin n))) (all : RepresentsAll bank) :
    1+n+n.choose 2+n.choose 3≤bank.length := by
  have sub : (slots n).toFinset⊆bank.toFinset := by
    intro s mem
    exact List.mem_toFinset.mpr (necessary bank all s (List.mem_toFinset.mp mem))
  rw [←slots_exact,←List.toFinset_card_of_nodup (slots_nodup n)]
  exact (Finset.card_le_card sub).trans (List.toFinset_card_le bank)

end PhysicalPnp.ClauseWalshTemplate
