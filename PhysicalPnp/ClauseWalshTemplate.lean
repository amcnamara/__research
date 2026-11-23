import PhysicalPnp.ClauseWalshBounds

/-! A fixed list of Walsh supports for all Boolean CNFs of width at most
three. The generator takes three rounds of insertions from the explicit
site list. Zero coefficients remain in their public slots. -/

namespace PhysicalPnp.ClauseWalshTemplate

open LocalReferenceSpin (Formula)
open ClauseWalsh (Terms coeff rawAt evaluate character)
open private coeff_absent coeff_distinct from PhysicalPnp.ClauseEnergyPolynomial
open private clause_supports from PhysicalPnp.ClauseWalshBounds
open private by_support from PhysicalPnp.ClauseWalsh

/-- All supports described by at most `d` choices from the `n` site names.
Repetitions of names and permutations are removed only at the final stage. -/
def candidates (n : ℕ) : ℕ→List (Finset (Fin n))
  | 0 => [∅]
  | d+1 =>
    let smaller := candidates n d
    ∅::(List.finRange n).flatMap (fun i=>smaller.map (insert i))

theorem mem_candidates (n d : ℕ) (s : Finset (Fin n)) : s∈candidates n d ↔ s.card≤d := by
  induction d generalizing s with
  | zero => simp [candidates]
  | succ d ih =>
    simp only [candidates,List.mem_cons,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map]
    constructor
    · rintro (rfl|⟨i,t,mem,rfl⟩)
      · simp
      · exact (Finset.card_insert_le i t).trans (Nat.succ_le_succ ((ih t).mp mem))
    · intro small
      by_cases empty : s=∅
      · exact .inl empty
      obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr empty
      refine .inr ⟨i,s.erase i,(ih _).mpr ?_,Finset.insert_erase hi⟩
      have h := Finset.card_erase_add_one hi
      omega

private theorem constant_flatMap (xs : List α) (f : α→List β) (m : ℕ) (h : ∀x,(f x).length=m) :
    (xs.flatMap f).length=xs.length*m := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,h,Nat.succ_mul,Nat.add_comm]

theorem candidate_count (n : ℕ) : (candidates n 3).length=1+n*(1+n*(1+n)) := by
  have step (d : ℕ) : (candidates n (d+1)).length=1+n*(candidates n d).length := by
    simp only [candidates,List.length_cons]
    rw [constant_flatMap _ _ (candidates n d).length (fun i=>List.length_map ..),List.length_finRange]
    omega
  rw [step,step,step]
  simp [candidates]

def slots (n : ℕ) := (candidates n 3).dedup

@[simp] theorem mem_slots (s : Finset (Fin n)) : s∈slots n ↔ s.card≤3 := by
  rw [slots,List.mem_dedup,mem_candidates]

theorem slots_nodup (n : ℕ) : (slots n).Nodup := List.nodup_dedup _

theorem slots_bound (n : ℕ) : (slots n).length≤(n+1)^3 := by
  have h := (List.dedup_sublist (candidates n 3)).length_le
  rw [candidate_count] at h
  exact h.trans (by nlinarith [Nat.zero_le (n*n)])

/-- Coefficients use a common scale of eight even if fewer than three
literals occur in every clause. -/
def coefficient (F : Formula n) (s : Finset (Fin n)) : ℤ := coeff (rawAt 3 F) s

def records (F : Formula n) : Terms n :=
  let ts := rawAt 3 F
  (slots n).map (fun s=>(s,coeff ts s))

theorem record_supports (F : Formula n) : (records F).map Prod.fst=slots n := by
  simp [records,Function.comp_def]

theorem coefficient_bound (F : Formula n) (narrow : ∀ c∈F,c.length≤3) (s : Finset (Fin n)) :
    |coefficient F s|≤8*(F.length:ℤ) := by
  have h := (ClauseWalsh.coefficient_bound (rawAt 3 F) s).trans_eq (ClauseWalsh.raw_norm 3 F narrow)
  simpa only [coefficient,show (2:ℤ)^3=8 by decide,mul_comm] using h

theorem coefficient_outside (F : Formula n) (narrow : ∀ c∈F,c.length≤3) (s : Finset (Fin n))
    (outside : 3<s.card) : coefficient F s=0 := by
  apply coeff_absent
  rintro mem
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
  obtain ⟨c,hc,term⟩ := List.mem_flatMap.mp hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp term
  exact (Nat.not_lt_of_ge ((clause_supports c q hq).trans (narrow c hc))) outside

theorem record_coeff (F : Formula n) (narrow : ∀ c∈F,c.length≤3) (s : Finset (Fin n)) :
    coeff (records F) s=coefficient F s := by
  change ClauseEnergyPolynomial.coeff ((slots n).map (fun s=>(s,coefficient F s))) s=_
  rw [coeff_distinct _ _ (slots_nodup n)]
  simp only [mem_slots]
  split
  · rfl
  · exact (coefficient_outside F narrow s (by omega)).symm

theorem exact (F : Formula n) (narrow : ∀ c∈F,c.length≤3) (x : Fin n→Bool) :
    evaluate x (records F)=8*(EqualityChainCut.violations F x:ℤ) := by
  rw [by_support]
  simp_rw [show ∀ s,ClauseEnergyPolynomial.coeff (records F) s=coefficient F s from record_coeff F narrow]
  rw [show (∑ s : Finset (Fin n),coefficient F s*character s x)=evaluate x (rawAt 3 F) from
    (by_support _ x).symm,ClauseWalsh.rawAt_exact 3 F narrow]
  rfl

theorem sum_slots (F : Formula n) (narrow : ∀ c∈F,c.length≤3) (x : Fin n→Bool) :
    (∑ i : Fin (slots n).length,
      coefficient F ((slots n).get i)*character ((slots n).get i) x)=8*(EqualityChainCut.violations F x:ℤ) := by
  rw [←exact F narrow x,←List.sum_ofFn]
  change _=((slots n).map (fun s=>(s,coefficient F s)) |>.map (fun p=>p.2*character p.1 x)).sum
  rw [List.map_map]
  exact congrArg List.sum (List.ofFn_getElem_eq_map (slots n) (fun s=>coefficient F s*character s x))

end PhysicalPnp.ClauseWalshTemplate
