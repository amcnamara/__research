import PhysicalPnp.IncidenceBagColorFileReadNative
import PhysicalPnp.IncidenceBagFormulaFallback

/-! Recover the canonical dense numeric names of a compiled incidence term.
The raw validator still checks literal signs, clause supports and injectivity;
having the expected recovered demand length alone is not a chart certificate. -/
namespace PhysicalPnp.IncidenceBag.Color.FileRead.Guard

open Std.Sat
open Formula
open Formula.Setup
open Work (Term)
open private cons_natural from PhysicalPnp.IncidenceBagFormula
open private footprint_bound from PhysicalPnp.IncidenceBagFormulaFallback

private theorem mapped (t : Tree v c) (names : Fin v→A) (fresh : Hidden t→A) (key : A→B) :
    let src:=fragment t names fresh
    let dst:=fragment t (key∘names) (key∘fresh)
    src.closed.relabel key=dst.closed ∧ ∀j,(src.active j).relabel key=dst.active j := by
  induction t with
  | leaf=>exact ⟨rfl,fun j=>j.elim0⟩
  | newVar t ih=>exact ih _ _
  | newClause t ih=>
    obtain ⟨a,b⟩:=ih names fresh
    refine ⟨a,?_⟩; intro j
    cases j using Fin.cases with | zero=>rfl | succ i=>exact b i
  | literal i j val t ih=>
    obtain ⟨a,b⟩:=ih names fresh
    refine ⟨a,?_⟩; intro k
    by_cases h:k=j
    · subst k; simp only [fragment,Function.update_self,CNF.Clause.relabel,List.map_cons,Function.comp_apply,
        Prod.map_fst,Prod.map_snd] at *
      exact congrArg (_::·) (b j)
    · simpa only [fragment,Function.update_of_ne h] using b k
  | forgetVar t ih=>
    have h:=ih (Fin.cons (fresh none) names) (fresh∘some)
    simpa only [fragment,cons_natural,Function.comp_apply,Function.comp_assoc] using h
  | forgetClause t ih=>
    obtain ⟨a,b⟩:=ih names fresh
    exact ⟨congrArg₂ List.cons (b 0) a,fun j=>b j.succ⟩
  | join l r il ir=>
    obtain ⟨al,bl⟩:=il names (fresh∘Sum.inl)
    obtain ⟨ar,br⟩:=ir names (fresh∘Sum.inr)
    exact ⟨(List.map_append ..).trans (congrArg₂ List.append al ar),
      fun j=>(List.map_append ..).trans (congrArg₂ List.append (bl j) (br j))⟩
  | permute σ τ t ih=>
    obtain ⟨a,b⟩:=ih (names∘σ.symm) fresh
    exact ⟨a,fun j=>b (τ j)⟩

def keys (n : ℕ) := (List.range n).toArray

private theorem mounted_names (t : Term 0 0) :
    (proposal t (keys (slots t))).names.get=Fin.val := by
  funext i
  have room:i.val<slots t := by simpa only [slots_eq] using i.isLt
  simp [proposal,Vector.get,nameAt,keys,room]

theorem dense_formula (t : Term 0 0) :
    chartFormula (proposal t (keys (slots t)))=(Formula.compile (Work.tree t)).relabel Fin.val := by
  have h:=(mapped (Work.tree t) (Fin.elim0 : Fin 0→Fin (count (Work.tree t))) (index (Work.tree t)) Fin.val).1
  change (Formula.compile (Work.tree t)).relabel Fin.val=_ at h
  have emptyMap : Fin.val∘(Fin.elim0 : Fin 0→Fin (count (Work.tree t)))=(Fin.elim0 : Fin 0→ℕ) := Subsingleton.elim ..
  unfold chartFormula
  rw [mounted_names]
  rw [emptyMap] at h
  exact h.symm

theorem dense_validate (t : Tree 0 0) :
    (validate (Examples.word t) (Work.store t) (keys (slots (Work.store t)))).value=true := by
  have size : (keys (slots (Work.store t))).size=slots (Work.store t) := by simp [keys]
  refine (validate_iff ..).mpr ⟨size,_,Examples.parsed_word t,(accepts_iff ..).mpr ⟨?_,?_⟩⟩
  · rw [proposal_names _ _ size]; exact List.nodup_range
  · rw [dense_formula,Work.tree_store]

private theorem root_slots (t : Term v c) : v+c≤Work.nodes t := by
  induction t <;> simp only [Work.nodes] <;> omega

private theorem width_nodes (t : Term v c) : Work.width t≤Work.nodes t := by
  induction t with
  | leaf=>decide
  | newVar t ih | newClause t ih | literal _ _ _ t ih | forgetVar t ih | forgetClause t ih | permute _ _ t ih=>
    have shape:=root_slots t
    simp only [Work.width,max_le_iff,Work.bagSize,Work.nodes]; omega
  | join l r il ir=>
    have shape:=root_slots l
    simp only [Work.width,max_le_iff,Work.bagSize,Work.nodes]; omega

theorem source_nodes (k : ℕ) (f : Bits (Cycle.size k*2)) :
    Work.nodes (Work.store (completed (Twins.graph k) 2 f))≤62*Cycle.size k+7 := by
  rw [node_agreement,Work.tree_store]
  have n:=Examples.test_nodes (Twins.chart k) (Examples.complement f)
  rw [Twins.nodes] at n
  exact n.trans (by omega)

theorem source_slots (t : Term v c) : slots t≤Work.nodes t := by
  rw [slots_eq,node_agreement]; have h:=counts_le_nodes (Work.tree t); omega

theorem source_footprint (t : Term v c) : footprint t≤(Work.nodes t+1)*Work.nodes t :=
  footprint_bound _ _ (width_nodes t)

theorem key_bits (n : ℕ) : nameBits (keys n)≤n^2 := by
  have bits (i : ℕ) : i.size ≤ i := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold nameBits keys
  simp only [List.toList_toArray]
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [List.range_succ,List.map_append,List.sum_append]
    simp only [List.map_singleton,List.sum_singleton]
    nlinarith [bits n]

end PhysicalPnp.IncidenceBag.Color.FileRead.Guard
