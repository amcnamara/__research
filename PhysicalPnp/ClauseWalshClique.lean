import PhysicalPnp.ClauseParityBudget
import PhysicalPnp.IsingPatchNetwork

/-! One positive two-literal clause for every unordered pair. Its actual Walsh
records measure all pair differences on the original sites and a reference
spin. A single all-true assignment solves the CNF. -/

namespace PhysicalPnp.ClauseWalshClique

open IsingPatchNetwork (Increasing)
open ClauseWalsh (Terms Term table raw coeff parity)
open LocalReferenceSpin (Formula)
open Std.Sat (CNF)
open private coeff_absent from PhysicalPnp.ClauseEnergyPolynomial

def edges (n : ℕ) := List.ofFn (Encodable.fintypeEquivFin (α:=Increasing n)).symm
def arm (e : Increasing n) : CNF.Clause (Fin n) := [(e.val.1,true),(e.val.2,true)]
def formula (n : ℕ) : Formula n := (edges n).map arm
def rows (n : ℕ) := ClauseParityEnergy.supports (ClauseParityEnergy.moving (table (formula n)))

@[simp] theorem mem_edges (e : Increasing n) : e∈edges n :=
  List.mem_ofFn.mpr ⟨Encodable.fintypeEquivFin e,Equiv.symm_apply_apply ..⟩

theorem satisfies (n : ℕ) : (formula n).eval (fun _=>true)=true := by
  simp [formula,arm,CNF.eval,CNF.Clause.eval]

theorem incident (hn : 2≤n) (i : Fin n) : ∃ e : Increasing n,e.val.1=i ∨ e.val.2=i := by
  by_cases h : i.val=0
  · exact ⟨⟨(i,⟨1,by omega⟩),by change i.val<1; omega⟩,.inl rfl⟩
  · exact ⟨⟨(⟨0,by omega⟩,i),by change (0 : ℕ) < i.val; omega⟩,.inr rfl⟩

theorem width (hn : 2≤n) : ClauseWalsh.width (formula n)=2 := by
  apply Nat.le_antisymm
  · apply ClauseWalsh.width_le
    intro c hc
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hc
    exact le_refl _
  · obtain ⟨e,_⟩ := incident hn (⟨0,by omega⟩ : Fin n)
    exact ClauseWalsh.width_spec _ (arm e) (List.mem_map.mpr ⟨e,mem_edges _,rfl⟩)

private def four (e : Increasing n) : Terms n :=
  [(∅,1),({e.val.2},1),({e.val.1},1),({e.val.1,e.val.2},1)]

private theorem expanded (hn : 2≤n) : raw (formula n)=(edges n).flatMap four := by
  unfold raw
  rw [width hn]
  simp only [ClauseWalsh.rawAt,formula,List.flatMap_map]
  apply List.flatMap_congr
  intro e _
  simp [arm,ClauseWalsh.clause,ClauseWalsh.shifted,ClauseWalsh.toggle,ClauseWalsh.polarity,
    ClauseWalsh.liftScale,four,e.property.ne]

private theorem four_coeff (es : List (Increasing n)) (s : Finset (Fin n)) :
    coeff (es.flatMap four) s=(((es.flatMap four).map Prod.fst).count s:ℤ) := by
  have count (ts : Terms n) (one : ∀ p∈ts,p.2=1) :
      coeff ts s=((ts.map Prod.fst).count s:ℤ) := by
    induction ts with
    | nil => rfl
    | cons p ts ih =>
      have hp := one p List.mem_cons_self
      have tail := ih (fun q h=>one q (List.mem_cons_of_mem _ h))
      change (if p.1=s then p.2 else 0)+coeff ts s=_
      rw [tail,hp]
      by_cases eq : p.1=s <;> simp [eq,List.count_cons,add_comm]
  apply count
  rintro p h
  obtain ⟨e,_,mem⟩ := List.mem_flatMap.mp h
  simp only [four,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl <;> rfl

theorem row_iff (hn : 2≤n) (s : Finset (Fin n)) :
    s∈rows n ↔ (∃ i : Fin n,s={i}) ∨ ∃ e : Increasing n,s={e.val.1,e.val.2} := by
  have keys : s∈((edges n).flatMap four).map Prod.fst ↔
      s=∅ ∨ (∃ i : Fin n,s={i}) ∨ ∃ e : Increasing n,s={e.val.1,e.val.2} := by
    constructor
    · rintro h
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      obtain ⟨e,_,hp⟩ := List.mem_flatMap.mp hp
      simp only [four,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl
      · exact .inl rfl
      · exact .inr (.inl ⟨_,rfl⟩)
      · exact .inr (.inl ⟨_,rfl⟩)
      · exact .inr (.inr ⟨_,rfl⟩)
    · rintro (rfl|⟨i,rfl⟩|⟨e,rfl⟩)
      · obtain ⟨e,_⟩ := incident hn (⟨0,by omega⟩ : Fin n)
        exact List.mem_map.mpr ⟨(∅,1),List.mem_flatMap.mpr ⟨e,mem_edges e,by simp [four]⟩,rfl⟩
      · obtain ⟨e,he⟩ := incident hn i
        exact List.mem_map.mpr ⟨({i},1),List.mem_flatMap.mpr ⟨e,mem_edges e,by rcases he with rfl|rfl <;> simp [four]⟩,rfl⟩
      · exact List.mem_map.mpr ⟨(_,1),List.mem_flatMap.mpr ⟨e,mem_edges e,by simp [four]⟩,rfl⟩
  have occurring : s∈rows n ↔ s≠∅ ∧ s∈((edges n).flatMap four).map Prod.fst := by
    constructor
    · intro h
      obtain ⟨⟨u,c⟩,hm,rfl⟩ := List.mem_map.mp h
      obtain ⟨ht,nz⟩ := List.mem_filter.mp hm
      obtain ⟨eq,pos⟩ := (ClauseWalsh.table_mem _ _ _).1 ht
      rw [expanded hn] at eq
      refine ⟨bne_iff_ne.mp nz,?_⟩
      by_contra missing
      exact pos (eq.symm.trans (coeff_absent _ _ missing))
    · rintro ⟨nz,mem⟩
      let c := coeff (raw (formula n)) s
      have pos : c≠0 := by
        change coeff (raw (formula n)) s≠0
        rw [expanded hn,four_coeff]
        have := List.count_pos_iff.mpr mem
        omega
      exact List.mem_map.mpr ⟨(s,c),List.mem_filter.mpr ⟨(ClauseWalsh.table_mem ..).2 ⟨rfl,pos⟩,bne_iff_ne.mpr nz⟩,rfl⟩
  rw [occurring,keys]
  constructor
  · rintro ⟨nonempty,empty|rest⟩
    · exact (nonempty empty).elim
    · exact rest
  · intro h
    refine ⟨?_,.inr h⟩
    rcases h with ⟨i,rfl⟩|⟨e,rfl⟩ <;> simp

end PhysicalPnp.ClauseWalshClique
