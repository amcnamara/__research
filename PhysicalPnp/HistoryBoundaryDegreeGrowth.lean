import PhysicalPnp.HistoryBoundaryDegreeTrials
import PhysicalPnp.HistoryBoundaryConjunction

/-! A homogeneous two-input AND gate has degree two. Its depth-d response
to the d witness bits has degree exactly d. The order on this same verifier
also gives an exact one-trajectory test for its history file. -/
namespace PhysicalPnp.HistoryBoundaryDegreeGrowth

open HistoryBoundaryDegree
open HistoryBoundaryConjunction (device rule)

/-- Any representation of a single monomial must have degree at least the
size of its support, even if many terms would cancel on particular inputs. -/
theorem monomial_degree (s : Support n) (k : ℕ) :
    DegreeAtMost (fun x => value {s} (support x)) k ↔ s.card ≤ k := by
  constructor
  · intro deg
    obtain ⟨m,_,small,hit⟩ := low_weight _ k deg (vector s) (by simp)
    have sub : s ⊆ m := by simpa only [support_vector,singleton_value,decide_eq_true_eq] using hit
    exact (Finset.card_le_card sub).trans small
  · intro h
    exact ⟨{s},by simpa [Bounded] using h,fun _ => rfl⟩

theorem gate_degree (k : ℕ) :
    DegreeAtMost (fun x : Bits 3 => rule (x 0) (x 1) (x 2)) k ↔ 2≤k := by
  let pair : Support 3 := {1,2}
  have form : (fun x : Bits 3 => rule (x 0) (x 1) (x 2)) = fun x => value {pair} (support x) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [pair,rule,support,Finset.insert_subset_iff]
  rw [form,monomial_degree,show pair.card=2 by decide]

theorem response_monomial (d : ℕ) :
    response device [] d d = fun x => value {(Finset.univ : Support d)} (support x) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  change evolve rule (Verification.loadPair device [] (List.ofFn x)) d 0 = true ↔ _
  rw [HistoryBoundaryConjunction.accepts_exactly_ones _ _ (by simp),singleton_value,decide_eq_true_eq]
  constructor
  · intro h i _
    have full : x=fun _ => true := List.ofFn_injective (by simpa using h)
    simp [support,full]
  · intro h
    have full : x=fun _ => true := funext fun i => by simpa [support] using h (Finset.mem_univ i)
    simp [full]

theorem response_degree (d k : ℕ) : DegreeAtMost (response device [] d d) k ↔ d≤k := by
  simp only [response_monomial,monomial_degree,Finset.card_univ,Fintype.card_fin]

/-- With every certificate length included, a weight cap below d still misses
the only witness. One ordered run on the same file accepts. -/
theorem search_contrast (d k : ℕ) (small : k<d) :
    findWord device [] d d k=none ∧ HistoryCNF.binarySATLanguage (HistoryBoundaryConjunction.file d)=true ∧
      HistoryBoundaryMonotone.evaluate device [] d d=(true,d^2) := by
  refine ⟨?_,HistoryBoundaryConjunction.all_lengths d⟩
  cases found : findWord device [] d d k with
  | none => rfl
  | some z =>
    obtain ⟨short,yes⟩ := found_word device [] z d d k found
    have allOnes := (HistoryBoundaryConjunction.accepts_exactly_ones z d short).mp yes
    obtain ⟨n,_,s,weight,rfl⟩ := (mem_trials z d k).mp (List.mem_of_find?_eq_some found)
    have length : n=d := by simpa using congrArg List.length allOnes
    subst n
    have exactHit : response device [] d d (vector s)=true := yes
    have subset : (Finset.univ : Support d)⊆s := by
      simpa only [response_monomial,singleton_value,support_vector,decide_eq_true_eq] using exactHit
    have many : d≤k := by simpa using (Finset.card_le_card subset).trans weight
    omega

private theorem shifted (a : Bool) (z : Word) (j : ℕ) :
    Verification.loadPair device [a] z ((j:ℤ)+1) = Verification.loadPair device [] z (j:ℤ) := by
  have nonneg : ¬ (j:ℤ)+1<0 := by omega
  have idx : ((j:ℤ)+1).toNat=j+1 := by omega
  simp [Verification.loadPair,device,layout,nonneg,idx,not_lt.mpr (Int.natCast_nonneg j)]

/-- Adding a single public bit uses the same gate and adds one tick. Its
value can annihilate the whole response without changing the cone geometry. -/
theorem public_bit (a : Bool) (z : Word) (d : ℕ) :
    result device [a] z (d+1) = (a && result device [] z d) := by
  apply Bool.eq_iff_iff.mpr
  change evolve rule _ (d+1) 0=true ↔ (a && evolve rule _ d 0)=true
  rw [HistoryBoundaryConjunction.interval,Bool.and_eq_true,HistoryBoundaryConjunction.interval]
  simp only [zero_add]
  constructor
  · intro allHits
    refine ⟨allHits 0 (Nat.zero_le _),fun j hj => ?_⟩
    have hit := allHits (j+1) (by omega)
    simpa only [Nat.cast_succ,shifted] using hit
  · rintro ⟨first,rest⟩ j hj
    cases j with
    | zero => exact first
    | succ j => simpa only [Nat.cast_succ,shifted] using rest j (by omega)

/-- The same two-state apparatus, witness width d and deadline d+1 give
degree d and the zero polynomial on two public words of length one. -/
theorem matched (d k : ℕ) :
    (DegreeAtMost (response device [true] (d+1) d) k ↔ d≤k) ∧
    DegreeAtMost (response device [false] (d+1) d) 0 := by
  have yes : response device [true] (d+1) d=response device [] d d :=
    funext fun x => by simp [response,public_bit]
  refine ⟨yes ▸ response_degree d k,∅,by simp [Bounded],?_⟩
  intro x
  simp [response,public_bit,value]

end PhysicalPnp.HistoryBoundaryDegreeGrowth
