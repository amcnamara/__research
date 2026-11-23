import PhysicalPnp.ClauseWalshCliqueSize

/-! Changing the polarity of one of two unit clauses at the same clique
site changes satisfiability. Both public Walsh tables retain precisely
the nonconstant supports and preference signs of the original clique. -/

namespace PhysicalPnp.ClauseWalshClique

open LocalReferenceSpin (Formula)
open Std.Sat (CNF)
open ClauseWalsh (table raw coeff preferred)
open ClauseParityEnergy (moving supports)
open EqualityChainCut (violations)
open private expanded four_coeff from PhysicalPnp.ClauseWalshClique
open private frame emitLiteral emitFormula from PhysicalPnp.HistoryCNF

def matched (i : Fin n) (b : Bool) : Formula n :=
  [(i,true)]::[(i,b)]::formula n

def matchedRows (i : Fin n) (b : Bool) := supports (moving (table (matched i b)))

theorem matched_shape (i : Fin n) :
    (matched i true).map (List.map Prod.fst)=(matched i false).map (List.map Prod.fst) := rfl

theorem matched_eval (i : Fin n) (b : Bool) (x : Fin n→Bool) :
    (matched i b).eval x=true ↔ b=true ∧ x i=true ∧ (formula n).eval x=true := by
  cases h : x i <;> cases b <;> simp [matched,CNF.Clause.eval,h]

theorem matched_decides (i : Fin n) (b : Bool) : (matched i b).eval (fun _=>true)=b := by
  apply Bool.eq_iff_iff.mpr
  simp [matched_eval,satisfies]

/-- Both actual binary CNF words have identical prefixes and suffixes
around the second unit's one polarity bit. -/
theorem matched_word (i : Fin n) : ∃ pre post : Word, ∀ b : Bool,
    HistoryCNF.serialize (matched i b)=pre++b::post := by
  let digits := frame (fun d=>[d]) i.val.bits
  refine ⟨[true,true,true]++digits++[false,true,true],digits++false::HistoryCNF.serialize (formula n),?_⟩
  intro b
  simp [digits,HistoryCNF.serialize,matched,CNF.relabel,CNF.Clause.relabel,
    emitFormula,emitLiteral,frame,List.append_assoc]

theorem matched_binary (i : Fin n) (b : Bool) :
    HistoryCNF.BinarySAT (HistoryCNF.serialize (matched i b)) ↔ b=true := by
  rw [HistoryCNF.serialize_sat_iff]
  exact ⟨fun ⟨x,h⟩=>((matched_eval i b x).mp h).1,
    fun h=>⟨fun _=>true,(matched_decides i b).trans h⟩⟩

/-- The constant all-true row attains the minimum on both public instances. -/
theorem matched_optimum (i : Fin n) (b : Bool) :
    violations (matched i b) (fun _=>true)=(if b then 0 else 1) ∧
    ∀ x, (if b then 0 else 1)≤violations (matched i b) x := by
  constructor
  · have base := (EqualityChainCut.zero_violations ..).mpr (satisfies n)
    cases b <;> simpa [matched,violations,CNF.Clause.eval] using base
  · intro x
    cases b with
    | true => exact Nat.zero_le _
    | false =>
      apply Nat.pos_of_ne_zero
      intro h
      exact Bool.noConfusion ((matched_eval ..).mp ((EqualityChainCut.zero_violations ..).mp h)).1

theorem matched_width (hn : 2≤n) (i : Fin n) (b : Bool) : ClauseWalsh.width (matched i b)=2 := by
  change max 1 (max 1 (ClauseWalsh.width (formula n)))=2
  rw [width hn]
  decide

theorem matched_scale (hn : 2≤n) (i : Fin n) (b : Bool) : ClauseWalsh.scale (matched i b)=4 := by
  rw [ClauseWalsh.scale,matched_width hn]
  decide

private theorem matched_raw (hn : 2≤n) (i : Fin n) (b : Bool) :
    raw (matched i b)=[(∅,2),({i},2),(∅,2),({i},if b then 2 else -2)]++raw (formula n) := by
  simp only [raw,matched_width hn,width hn]
  cases b <;> simp [matched,ClauseWalsh.rawAt,ClauseWalsh.clause,ClauseWalsh.liftScale,
    ClauseWalsh.polarity,ClauseWalsh.shifted,ClauseWalsh.toggle]

/-- Complete coefficient change, including the constant and absent records. -/
theorem matched_coeff (hn : 2≤n) (i : Fin n) (b : Bool) (s : Finset (Fin n)) :
    coeff (table (matched i b)) s=coeff (table (formula n)) s+
      (if s=∅ then 4 else 0)+(if s={i} ∧ b=true then 4 else 0) := by
  simp only [table,coeff,ClauseEnergyPolynomial.collect_coeff,matched_raw hn]
  simp only [List.cons_append,List.nil_append,ClauseEnergyPolynomial.coeff]
  have distinct := (Finset.singleton_ne_empty i).symm
  by_cases empty : s=∅ <;> by_cases one : s={i} <;> cases b <;>
    simp [empty,one,eq_comm,distinct] <;> ring

private theorem moving_mem (F : Formula n) (s : Finset (Fin n)) :
    s∈supports (moving (table F)) ↔ s≠∅ ∧ coeff (table F) s≠0 := by
  simp only [table,coeff,ClauseEnergyPolynomial.collect_coeff]
  constructor
  · rintro mem
    obtain ⟨⟨t,c⟩,hm,rfl⟩ := List.mem_map.mp mem
    obtain ⟨row,nz⟩ := List.mem_filter.mp hm
    obtain ⟨eq,nonzero⟩ := (ClauseWalsh.table_mem F t c).mp row
    exact ⟨bne_iff_ne.mp nz,eq ▸ nonzero⟩
  · rintro ⟨nz,h⟩
    exact List.mem_map.mpr ⟨(s,coeff (raw F) s),List.mem_filter.mpr
      ⟨(ClauseWalsh.table_mem ..).mpr ⟨rfl,h⟩,bne_iff_ne.mpr nz⟩,rfl⟩

private theorem base_nonneg (hn : 2≤n) (s : Finset (Fin n)) : 0≤coeff (table (formula n)) s := by
  simp only [table,coeff,ClauseEnergyPolynomial.collect_coeff,expanded hn]
  rw [show ClauseEnergyPolynomial.coeff _ s=_ from four_coeff (edges n) s]
  positivity

theorem matched_rows_perm (hn : 2≤n) (i : Fin n) (b : Bool) : (matchedRows i b).Perm (rows n) := by
  have nd (F : Formula n) : (supports (moving (table F))).Nodup := by
    have sub : (supports (moving (table F))).Sublist ((table F).map Prod.fst) :=
      List.Sublist.map _ List.filter_sublist
    exact sub.nodup (ClauseWalsh.distinct_supports F)
  apply (List.perm_ext_iff_of_nodup (nd _) (nd _)).mpr
  intro s
  rw [moving_mem,moving_mem,matched_coeff hn]
  by_cases empty : s=∅
  · simp [empty]
  by_cases one : s={i}
  · have nz := ((moving_mem (formula n) s).mp ((row_iff hn s).mpr (.inl ⟨i,one⟩))).2
    have pos := base_nonneg hn s
    have flag : (s={i} ∧ b=true)↔b=true := and_iff_right one
    simp only [ne_eq,empty,not_false_eq_true,true_and,if_false,flag,add_zero]
    split <;> omega
  · simp [empty,one]

theorem matched_preferred (hn : 2≤n) (i : Fin n) (b : Bool) (s : Finset (Fin n)) (row : s∈rows n) :
    preferred (coeff (table (matched i b)) s)=true ∧ preferred (coeff (table (formula n)) s)=true := by
  obtain ⟨nz,h⟩ := (moving_mem _ _).mp row
  have pos : 0<coeff (table (formula n)) s := lt_of_le_of_ne (base_nonneg hn s) (Ne.symm h)
  simp only [preferred,decide_eq_true_eq,matched_coeff hn,nz,if_false,add_zero]
  split <;> omega

theorem matched_cut (i : Fin n) :
    IsingImprovement.weight (matched i true)
      (EqualityChainCut.candidate (matched i true) (fun _=>true))= -2 ∧
    ∀ mask,0≤IsingImprovement.weight (matched i false) mask := by
  constructor
  · rw [EqualityChainCut.candidate_weight,(matched_optimum i true).1]
    decide
  · intro mask
    by_contra! neg
    obtain ⟨x⟩ := (IsingImprovement.cuts_iff _).mp ⟨mask,neg⟩
    exact Bool.noConfusion ((matched_eval ..).mp x.property).1

end PhysicalPnp.ClauseWalshClique
