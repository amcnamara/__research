import PhysicalPnp.ClauseLinearForcer

/-! Allocate four private switches per source clause. Each emitted row
reads one original switch and two private switches from that clause.
The source names can be shared between arbitrarily many different clauses. -/

namespace PhysicalPnp.ClauseLinearCover

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseOccurrenceCycle (Source ThreeSlots source original)

def index (n m : ℕ) : (Fin n ⊕ (Fin m × Fin 4)) ≃ Fin (n+m*4) :=
  ((Equiv.refl _).sumCongr finProdFinEquiv).trans finSumFinEquiv

def data (m : ℕ) (i : Fin n) := index n m (.inl i)
def aux (n : ℕ) (k : Fin m) (j : Fin 4) := index n m (.inr (k,j))

def mapSite (A : Source n m) (k : Fin m) : ClauseLinearForcer.Name→Fin (n+m*4) :=
  Sum.elim (fun t=>data m (A k t).1) (aux n k)

def mount (A : Source n m) (k : Fin m) (j : Fin 6) :=
  (ClauseLinearForcer.row (fun t=>(A k t).2) j).relabel (mapSite A k)

def formula (A : Source n m) : Formula (n+m*4) := (List.finRange m).flatMap fun k=>List.ofFn (mount A k)
def encode (F : Formula n) (slots : ThreeSlots F) := formula (source F slots)

theorem count (A : Source n m) : (formula A).length=m*6 := by
  simp [formula,List.length_flatMap]

theorem eval_iff (A : Source n m) (y : Fin (n+m*4)→Bool) :
    (formula A).eval y=true ↔ ∀k,
    (ClauseLinearForcer.formula (fun t=>(A k t).2)).eval (y∘mapSite A k)=true := by
  simp [formula,mount,ClauseLinearForcer.formula,CNF.eval,List.all_eq_true,CNF.Clause.eval_relabel]

private theorem source_iff (A : Source n m) (x : Fin n→Bool) :
    (original A).eval x=true ↔ ∀k,ClauseLinearForcer.allowed (fun t=>(A k t).2) (fun t=>x (A k t).1)=true := by
  have atRow (k : Fin m) : (CNF.Clause.eval x (List.ofFn (A k)))=
      ClauseLinearForcer.allowed (fun t=>(A k t).2) (fun t=>x (A k t).1) := by
    rw [List.ofFn_eq_map]
    simp only [CNF.Clause.eval,List.any_map,ClauseLinearForcer.allowed,Function.comp_def]
  simp only [original,CNF.eval,List.all_eq_true,List.mem_ofFn,forall_exists_index]
  exact ⟨fun h k=>(atRow k).symm.trans (h _ k rfl),fun h _ k eq=>eq ▸ (atRow k).trans (h k)⟩

def lift (A : Source n m) (x : Fin n→Bool) : Fin (n+m*4)→Bool :=
  Sum.elim x (fun p=>ClauseLinearForcer.privateBits (fun t=>x (A p.1 t).1==(A p.1 t).2) p.2) ∘ (index n m).symm

theorem lift_data (A : Source n m) (x : Fin n→Bool) (i : Fin n) : lift A x (data m i)=x i := by
  simp [lift,data]

private theorem on_mount (A : Source n m) (x : Fin n→Bool) (k : Fin m) :
    lift A x∘mapSite A k=ClauseLinearForcer.fill (fun t=>(A k t).2) (fun t=>x (A k t).1) := by
  funext z
  cases z <;> simp [lift,mapSite,data,aux,ClauseLinearForcer.fill]

theorem lift_accepts (A : Source n m) (x : Fin n→Bool) :
    (formula A).eval (lift A x)=true ↔ (original A).eval x=true := by
  simp only [eval_iff,on_mount,ClauseLinearForcer.lift_ok,source_iff]

theorem project_accepts (A : Source n m) (y : Fin (n+m*4)→Bool) (h : (formula A).eval y=true) :
    (original A).eval (y∘data m)=true := by
  apply (source_iff ..).mpr
  intro k
  exact ClauseLinearForcer.project_ok _ _ ((eval_iff ..).mp h k)

theorem encode_sat (F : Formula n) (slots : ThreeSlots F) :
    (∃y,(encode F slots).eval y=true) ↔ ∃x,F.eval x=true := by
  let A := source F slots
  have original_eq : original A=F := ClauseOccurrenceCycle.original_source F slots
  exact ⟨fun ⟨y,h⟩=>⟨_,original_eq ▸ project_accepts A y h⟩,
    fun ⟨x,h⟩=>⟨_,(lift_accepts A x).mpr (original_eq.symm ▸ h)⟩⟩

end PhysicalPnp.ClauseLinearCover
