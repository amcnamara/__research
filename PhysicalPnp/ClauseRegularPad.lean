import PhysicalPnp.ClauseEvenPadShape
import PhysicalPnp.ClauseSparseEliminateSize

/-! A signed affine plane of order three. Its nine points are indexed
by 3x+y. The four groups of three rows are the two axial directions and
the lines of slope one and two. Each point has two incidences of each
sign. At least one positive, nonzero point belongs to every signed row.
A block can consequently be attached at point zero to an arbitrary host
without restricting either host value. -/
namespace PhysicalPnp.ClauseRegularPad

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseLinearProbe (Proper Linear OverlapOne names)
open ClauseLinearFold (degree)
open ClauseSparseEliminate (occurrences)

def row : Fin 12 → CNF.Clause (Fin 9) := ![
  [(0,true),(3,true),(6,true)],
  [(1,false),(4,true),(7,false)],
  [(2,true),(5,false),(8,true)],
  [(0,false),(1,true),(2,false)],
  [(3,false),(4,false),(5,true)],
  [(6,false),(7,false),(8,true)],
  [(0,true),(4,true),(8,false)],
  [(1,false),(5,false),(6,true)],
  [(2,false),(3,false),(7,true)],
  [(0,false),(5,true),(7,true)],
  [(1,true),(3,true),(8,false)],
  [(2,true),(4,false),(6,false)]]

def block : Formula 9 := List.ofFn row

theorem neutral : ∀b : Bool,block.eval (Fin.cases b (fun _=>true))=true := by decide +kernel

theorem local_sign : ∀(i : Fin 9) (b : Bool),occurrences block i b=2 := by decide +kernel

theorem local_degree : ∀i : Fin 9,degree block i=4 := by decide +kernel

theorem local_rows : ∀(i : Fin 9) (b : Bool),
    ClauseSparseEliminate.rowCount block i b=2 := by decide +kernel

theorem local_proper : Proper block := by
  have allRows : ∀i,(names (row i)).Nodup ∧ (row i).length=3 := by decide +kernel
  intro c hc
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
  exact allRows i

theorem local_linear : Linear block := by
  have one : ∀i j : Fin 12,i<j → ((names (row i)).toFinset ∩ (names (row j)).toFinset).card≤1 := by
    decide +kernel
  apply List.pairwise_ofFn.mpr
  intro i j lt a ai aj b bi bj
  exact Finset.card_le_one.mp (one i j lt) b (by simpa using And.intro bi bj)
    a (by simpa using And.intro ai aj)

def sites (n : ℕ) := n*9
def index (n : ℕ) : Fin n × Fin 9 ≃ Fin (sites n) := finProdFinEquiv

def mount (i : Fin n) : Fin 9 ↪ Fin (sites n) :=
  ⟨fun j=>index n (i,j),fun _ _ eq=>congrArg Prod.snd ((index n).injective eq)⟩

def data (n : ℕ) : Fin n ↪ Fin (sites n) :=
  ⟨fun i=>mount i 0,fun _ _ eq=>congrArg Prod.fst ((index n).injective eq)⟩

def privateSite (i : Fin n) (j : Fin 8) := mount i j.succ

theorem mount_eq (i k : Fin n) (j l : Fin 9) : mount i j=mount k l ↔ i=k ∧ j=l :=
  ⟨fun eq=>Prod.mk.inj ((index n).injective eq),by rintro ⟨rfl,rfl⟩; rfl⟩

def mounted (i : Fin n) := block.relabel (mount i)

def formula (F : Formula n) : Formula (sites n) :=
  F.relabel (data n) ++ (List.finRange n).flatMap mounted

def project (x : Fin (sites n)→Bool) : Fin n→Bool := x ∘ data n

def lift (x : Fin n→Bool) (p : Fin (sites n)) : Bool :=
  let ij:=(index n).symm p
  if ij.2=0 then x ij.1 else true

@[simp] theorem lift_at (x : Fin n→Bool) (i : Fin n) (j : Fin 9) :
    lift x (mount i j)=if j=0 then x i else true := by simp [lift,mount]

@[simp] theorem lift_data (x : Fin n→Bool) (i : Fin n) : lift x (data n i)=x i := by
  change lift x (mount i 0)=_
  simp

@[simp] theorem lift_private (x : Fin n→Bool) (i : Fin n) (j : Fin 8) : lift x (privateSite i j)=true := by
  simp [privateSite]

theorem lift_eval (F : Formula n) (x : Fin n→Bool) : (formula F).eval (lift x)=F.eval x := by
  have pass (i : Fin n) : (mounted i).eval (lift x)=true := by
    have eq : lift x ∘ mount i=Fin.cases (x i) (fun _=>true) := by
      funext j
      induction j using Fin.cases <;> simp
    rw [mounted,CNF.eval_relabel,eq]
    exact neutral _
  have allPass : CNF.eval (lift x) ((List.finRange n).flatMap mounted)=true := by
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨i,_,mi⟩ := List.mem_flatMap.mp hc
    exact List.all_eq_true.mp (pass i) c mi
  have same : lift x ∘ data n=x := funext (lift_data x)
  change ((F.relabel (data n) ++ _).all _)=_
  rw [List.all_append]
  change ((F.relabel (data n)).eval (lift x) && CNF.eval (lift x) ((List.finRange n).flatMap mounted))=_
  rw [allPass,CNF.eval_relabel,same,Bool.and_true]

theorem project_eval (F : Formula n) (x : Fin (sites n)→Bool) (yes : (formula F).eval x=true) :
    F.eval (project x)=true := by
  change ((F.relabel (data n) ++ _).all _)=true at yes
  rw [List.all_append,Bool.and_eq_true] at yes
  exact (CNF.eval_relabel ..) ▸ yes.1

theorem model_iff (F : Formula n) : (∃x,(formula F).eval x=true) ↔ ∃y,F.eval y=true :=
  ⟨fun ⟨x,h⟩=>⟨_,project_eval F x h⟩,fun ⟨y,h⟩=>⟨_,(lift_eval F y).trans h⟩⟩

theorem clause_count (F : Formula n) : (formula F).length=F.length+12*n := by
  simp [formula,List.length_flatMap,mounted,CNF.relabel,block,List.map_const',List.sum_replicate_nat,Nat.mul_comm]

theorem record_count (F : Formula n) : LocalCNF.records (formula F)=LocalCNF.records F+48*n := by
  have cost : LocalCNF.records block=48 := by decide +kernel
  have total (xs : List (Fin n)) : LocalCNF.records (xs.flatMap mounted)=48*xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih => simp [mounted,cost,ih,Nat.mul_succ,Nat.add_comm]
  simp [formula,total]

theorem serialized_bits (F : Formula n) :
    (HistoryCNF.serialize (formula F)).length≤1+(2*(n*9).size+3)*(LocalCNF.records F+48*n) := by
  have h:=HistoryCNF.serialize_length (formula F)
  rw [record_count] at h
  exact h

end PhysicalPnp.ClauseRegularPad
