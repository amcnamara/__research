import PhysicalPnp.ClauseLinearFoldDegree
import PhysicalPnp.ClauseLinearCoverShape

/-! A neutral proper ternary padding. The five rows correspond to vertices
of the graph with edges 03, 04, 12, 13, 14, 23 and 24. Each edge is a private
Boolean name and occurs at opposite signs at its endpoints. Row zero has one
additional host literal. True on every edge satisfies every row for either
host value. -/
namespace PhysicalPnp.ClauseEvenPad

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseLinearFold (degree)
open ClauseLinearProbe (Proper Linear OverlapOne names)

def row (s : Bool) : Fin 5 → CNF.Clause (Fin 8) := ![
  [(0,s),(1,false),(2,true)],
  [(3,false),(4,true),(5,false)],
  [(3,true),(6,false),(7,false)],
  [(1,true),(4,false),(6,true)],
  [(2,false),(5,true),(7,true)]]

def block (s : Bool) : Formula 8 := List.ofFn (row s)

theorem neutral : ∀s b : Bool,(block s).eval (Fin.cases b (fun _=>true))=true := by decide +kernel

theorem block_length (s : Bool) : (block s).length=5 := List.length_ofFn

theorem block_proper (s : Bool) : Proper (block s) := by
  have each : ∀s j,(names (row s j)).Nodup ∧ (row s j).length=3 := by decide +kernel
  intro c hc
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
  exact each s j

theorem block_linear (s : Bool) : Linear (block s) := by
  have h : ∀s (i j : Fin 5),i<j →
      (((names (row s i)).toFinset ∩ (names (row s j)).toFinset).card≤1) := by decide +kernel
  apply List.pairwise_ofFn.mpr
  intro i j lt a ai aj b bi bj
  exact Finset.card_le_one.mp (h s i j lt) b (by simpa using And.intro bi bj)
    a (by simpa using And.intro ai aj)

theorem block_port : ∀s : Bool,degree (block s) 0=1 ∧ ∃c∈block s,((0 : Fin 8),s)∈c := by decide +kernel

theorem block_edge : ∀(s : Bool) (j : Fin 7),degree (block s) j.succ=2 ∧
    ∀b : Bool,∃c∈block s,(j.succ,b)∈c := by decide +kernel

abbrev Key (n : ℕ) := Fin n × Fin 3

def sites (n : ℕ) := n+((n*3)*7)

def index (n : ℕ) : (Fin n ⊕ (Key n × Fin 7)) ≃ Fin (sites n) :=
  ((Equiv.refl _).sumCongr ((finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv)).trans finSumFinEquiv

def data (n : ℕ) : Fin n ↪ Fin (sites n) :=
  ⟨fun i=>index n (.inl i),fun _ _ eq=>Sum.inl.inj ((index n).injective eq)⟩

def privateSite (k : Key n) (j : Fin 7) := index n (.inr (k,j))

theorem private_inj (k l : Key n) (i j : Fin 7) :
    privateSite k i=privateSite l j ↔ k=l ∧ i=j :=
  ⟨fun eq=>Prod.mk.inj (Sum.inr.inj ((index n).injective eq)),by rintro ⟨rfl,rfl⟩; rfl⟩

theorem disjoint_site (i : Fin n) (k : Key n) (j : Fin 7) : data n i≠privateSite k j := by
  intro eq
  have bad : (Sum.inl i : Fin n ⊕ (Key n × Fin 7))=.inr (k,j) := (index n).injective eq
  cases bad

def mount (k : Key n) : Fin 8 ↪ Fin (sites n) where
  toFun := Fin.cases (data n k.1) (privateSite k)
  inj' := by
    intro a b eq
    induction a using Fin.cases <;> induction b using Fin.cases
    · rfl
    · exact (disjoint_site _ _ _ eq).elim
    · exact (disjoint_site _ _ _ eq.symm).elim
    · exact congrArg Fin.succ ((private_inj ..).mp eq).2

@[simp] theorem mount_port (k : Key n) : mount k 0=data n k.1 := rfl
@[simp] theorem mount_edge (k : Key n) (j : Fin 7) : mount k j.succ=privateSite k j := rfl

def sign (t : Fin 3) := decide (t≠1)

def active (F : Formula n) (k : Key n) : Bool := decide (k.2≠2) || decide (degree F k.1 % 2=1)

def allKeys (n : ℕ) : List (Key n) := List.ofFn (finProdFinEquiv.symm : Fin (n*3) → Key n)
def keys (F : Formula n) := (allKeys n).filter (active F)
def mounted (k : Key n) := (block (sign k.2)).relabel (mount k)

def formula (F : Formula n) : Formula (sites n) := F.relabel (data n) ++ (keys F).flatMap mounted

@[simp] theorem mem_keys (F : Formula n) (k : Key n) : k∈keys F ↔ active F k=true := by
  simp only [keys,List.mem_filter,allKeys,List.mem_ofFn]
  exact ⟨And.right,fun h=>⟨⟨_,finProdFinEquiv.symm_apply_apply k⟩,h⟩⟩

theorem keys_nodup (F : Formula n) : (keys F).Nodup :=
  List.Nodup.filter _ (List.nodup_ofFn.mpr finProdFinEquiv.symm.injective)

def lift (x : Fin n→Bool) : Fin (sites n)→Bool :=
  Sum.elim x (fun _=>true) ∘ (index n).symm

def project (y : Fin (sites n)→Bool) : Fin n→Bool := y ∘ data n

@[simp] theorem lift_data (x : Fin n→Bool) (i : Fin n) : lift x (data n i)=x i := by
  change Sum.elim x _ ((index n).symm ((index n) (.inl i)))=_
  simp

@[simp] theorem lift_private (x : Fin n→Bool) (k : Key n) (j : Fin 7) : lift x (privateSite k j)=true := by
  simp [lift,privateSite]

theorem lift_eval (F : Formula n) (x : Fin n→Bool) : (formula F).eval (lift x)=F.eval x := by
  have harmless (k : Key n) : (mounted k).eval (lift x)=true := by
    have restrict : lift x ∘ mount k=Fin.cases (x k.1) (fun _=>true) := by
      funext j
      induction j using Fin.cases <;> simp
    rw [mounted,CNF.eval_relabel,restrict]
    exact neutral _ _
  have yes : CNF.eval (lift x) ((keys F).flatMap mounted)=true := by
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨k,_,inRows⟩ := List.mem_flatMap.mp hc
    exact List.all_eq_true.mp (harmless k) c inRows
  have restrict : lift x ∘ data n=x := funext (lift_data x)
  change ((F.relabel (data n) ++ (keys F).flatMap mounted).all _) = _
  rw [List.all_append]
  change ((F.relabel (data n)).eval (lift x) && CNF.eval (lift x) ((keys F).flatMap mounted))=_
  rw [yes,CNF.eval_relabel,restrict,Bool.and_true]

theorem project_eval (F : Formula n) (y : Fin (sites n)→Bool) (sat : (formula F).eval y=true) : F.eval (project y)=true := by
  change ((F.relabel (data n) ++ (keys F).flatMap mounted).all _)=true at sat
  rw [List.all_append,Bool.and_eq_true] at sat
  exact (CNF.eval_relabel ..) ▸ sat.1

theorem model_iff (F : Formula n) : (∃y,(formula F).eval y=true) ↔ ∃x,F.eval x=true :=
  ⟨fun ⟨y,h⟩=>⟨_,project_eval F y h⟩,fun ⟨x,h⟩=>⟨_,(lift_eval F x).trans h⟩⟩

theorem clause_count (F : Formula n) : (formula F).length=F.length+5*(keys F).length := by
  have len (k : Key n) : (mounted k).length=5 := by simp [mounted,CNF.relabel,block]
  simp [formula,CNF.relabel,List.length_flatMap,len,List.map_const',List.sum_replicate_nat,Nat.mul_comm]

theorem resources (F : Formula n) : sites n=22*n ∧ (formula F).length≤F.length+15*n := by
  have count : (keys F).length≤n*3 := (List.length_filter_le ..).trans_eq (List.length_ofFn (f:=finProdFinEquiv.symm))
  rw [clause_count]
  constructor <;> unfold sites at * <;> omega

end PhysicalPnp.ClauseEvenPad
