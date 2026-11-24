import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-! A reversible rearrangement attaining the pure-reservoir capacity bound.
Accepting labels are put at the beginning of the output ordering. Initially
occupied joint slots have the system label as their rank, so they fill every
available accepting slot before spilling into the other outputs. -/
namespace PhysicalPnp.QuantumCoolingPermutation

/-- Number the accepted values first and the remaining values second, sorting
both lists by their ordinary numeric labels. -/
def front (G : Finset (Fin D)) : Equiv.Perm (Fin D) :=
  let others : {x : Fin D // x∉G} ≃ (↥Gᶜ : Type) := Equiv.subtypeEquivRight (fun _=>Finset.mem_compl.symm)
  let order := Equiv.sumCongr (G.orderIsoOfFin rfl).symm.toEquiv (others.trans ((Gᶜ).orderIsoOfFin rfl).symm.toEquiv)
  (Equiv.sumCompl (·∈G)).symm.trans (order.trans (finSumFinEquiv.trans (finCongr (by simp))))

theorem front_lt (G : Finset (Fin D)) (x : Fin D) : (front G x).val<G.card ↔ x∈G := by
  by_cases inside : x∈G <;> simp [front,Equiv.sumCompl,inside]

private def first (seed : Fin A) : Fin A := ⟨0,Nat.zero_lt_of_lt seed.isLt⟩

/-- The construction uses ordinary numbered slots and the entire given
accepting set G. Every component is an executable bijection. -/
def arrange (G : Finset (Fin D)) (seed : Fin A) : Equiv.Perm (Fin D × Fin A) :=
  let seedFirst := Equiv.prodCongr (Equiv.refl (Fin D)) (Equiv.swap seed (first seed))
  let index := (Equiv.prodComm (Fin D) (Fin A)).trans finProdFinEquiv
  let split := (finCongr (Nat.mul_comm A D)).trans finProdFinEquiv.symm
  seedFirst.trans (index.trans (split.trans (Equiv.prodCongr (front G).symm (Equiv.refl (Fin A)))))

theorem output_rank (G : Finset (Fin D)) (seed : Fin A) (x : Fin D) :
    (front G ((arrange G seed (x,seed)).1)).val=x.val/A := by
  simp [arrange,first,Fin.divNat]

theorem accepted_iff (G : Finset (Fin D)) (seed : Fin A) (x : Fin D) :
    (arrange G seed (x,seed)).1∈G ↔ x.val<G.card*A := by
  rw [←front_lt,output_rank]
  exact Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt seed.isLt)

def hitCount [Fintype S] [DecidableEq S] (p : Equiv.Perm (S×R)) (seed : R) (G : Finset S) :=
  (Finset.univ.filter (fun x : S=>(p (x,seed)).1∈G)).card

private def below (D k : ℕ) : {x : Fin D // x.val<k} ≃ Fin (min D k) where
  toFun x := ⟨x.val.val,lt_min x.val.isLt x.property⟩
  invFun i := ⟨⟨i.val,i.isLt.trans_le (min_le_left ..)⟩,i.isLt.trans_le (min_le_right ..)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem hit_count (G : Finset (Fin D)) (seed : Fin A) :
    hitCount (arrange G seed) seed G=min D (G.card*A) := by
  simp only [hitCount,accepted_iff,←Fintype.card_subtype]
  simpa only [Fintype.card_fin] using Fintype.card_congr (below D (G.card*A))

/-- A supplied Boolean acceptance test gives an entirely executable
permutation after tabulating that predicate on the D system labels. -/
def prepare (test : Fin D→Bool) (seed : Fin A) : Equiv.Perm (Fin D×Fin A) :=
  arrange (Finset.univ.filter (fun i=>test i)) seed

theorem prepare_count (test : Fin D→Bool) (seed : Fin A) :
    hitCount (prepare test seed) seed (Finset.univ.filter (fun i=>test i))=
      min D ((Finset.univ.filter (fun i=>test i)).card*A) := hit_count _ _

/-- Tabulate a supplied test, charging one query on each visited label.
Numeric sorting, simplification of the resulting permutation into gates,
and the cost internal to a predicate call are separate resources. -/
private def tabulate (test : Fin D→Bool) : List (Fin D) → List (Fin D) × ℕ
  | [] => ([],0)
  | i::is =>
    let tail := tabulate test is
    (if test i then i::tail.1 else tail.1,tail.2+1)

private theorem tabulate_eq (test : Fin D→Bool) (is : List (Fin D)) :
    tabulate test is=(is.filter test,is.length) := by
  induction is with
  | nil => rfl
  | cons i is ih => cases yes : test i <;> simp [tabulate,ih,yes]

def prepareCounted (test : Fin D→Bool) (seed : Fin A) : Equiv.Perm (Fin D×Fin A) × ℕ :=
  let table := tabulate test (List.finRange D)
  (arrange table.1.toFinset seed,table.2)

theorem setup_cost (test : Fin D→Bool) (seed : Fin A) :
    prepareCounted test seed=(prepare test seed,D) := by
  have same : ((List.finRange D).filter test).toFinset=Finset.univ.filter (fun i=>test i) := by
    ext i
    simp
  simp [prepareCounted,prepare,tabulate_eq,same]

end PhysicalPnp.QuantumCoolingPermutation
