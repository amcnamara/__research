import PhysicalPnp.ClauseRegularPadDegree
import PhysicalPnp.ClauseSpectralThermal
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Two copies of the nine-point regular padding share their host and have
disjoint private sites. The host polarity is reversed in the second actual
list of clauses. A fixed host contributes the same product of the two
one-block sector polynomials for either Boolean value. -/
namespace PhysicalPnp.ClauseThermalTwin

open LocalReferenceSpin (Formula)
open Std.Sat (CNF)
open EqualityChainCut (violations)
open ClauseRegularPad (block)
open private relabel_energy from PhysicalPnp.SpectralRawFormula

abbrev Mask := Fin 8→Bool
abbrev Pair := Mask × Mask
def bits (b : Bool) (q : Mask) : Fin 9→Bool := Fin.cases b q
def localEnergy (b : Bool) (q : Mask) := violations block (bits b q)
def reversed : Formula 9 := ClauseSparseEliminate.gauge (fun j=>decide (j=0)) block

set_option maxHeartbeats 2000000 in
theorem reversed_energy : ∀(b : Bool) (q : Mask),violations reversed (bits b q)=localEnergy (!b) q := by
  decide +kernel

def localWeight [CommSemiring R] (z : R) (b : Bool) := ∑q : Mask,z^localEnergy b q

def factor [CommSemiring R] (z : R) := localWeight z false*localWeight z true

theorem local_sum [CommSemiring R] (z : R) (b : Bool) :
    (∑r : Pair,z^(localEnergy b r.1+localEnergy (!b) r.2))=factor z := by
  rw [Fintype.sum_prod_type]
  simp only [pow_add,←Finset.mul_sum,←Finset.sum_mul]
  cases b <;> simp [factor,localWeight,mul_comm]

theorem local_zero [CommSemiring R] (b : Bool) :
    localWeight (0:R) b=if b then 24 else 27 := by
  classical
  have count := ClauseRegularPad.extensions b
  unfold localWeight
  simp only [localEnergy,zero_pow_eq,EqualityChainCut.zero_violations]
  rw [←Finset.sum_filter]
  simpa [bits] using congrArg (fun k : ℕ=>(k:R)) count

@[simp] theorem factor_zero [CommSemiring R] : factor (0:R)=648 := by
  simp [factor,local_zero]
  norm_num

def sites (n : ℕ) := n+n*(8+8)
abbrev Address (n : ℕ) := Fin n ⊕ (Fin n × (Fin 8 ⊕ Fin 8))
def index (n : ℕ) : Address n ≃ Fin (sites n) :=
  ((Equiv.refl _).sumCongr (((Equiv.refl _).prodCongr finSumFinEquiv).trans finProdFinEquiv)).trans finSumFinEquiv

def data (n : ℕ) (i : Fin n) := index n (.inl i)
def left (i : Fin n) (j : Fin 8) := index n (.inr (i,.inl j))
def right (i : Fin n) (j : Fin 8) := index n (.inr (i,.inr j))

def first (i : Fin n) : Fin 9→Fin (sites n) := Fin.cases (data n i) (left i)
def second (i : Fin n) : Fin 9→Fin (sites n) := Fin.cases (data n i) (right i)
def twin (i : Fin n) : Formula (sites n) := block.relabel (first i) ++ reversed.relabel (second i)
def formula (F : Formula n) : Formula (sites n) := F.relabel (data n) ++ (List.finRange n).flatMap twin

def project (y : Fin (sites n)→Bool) := y ∘ data n
def assemble (x : Fin n→Bool) (q : Fin n→Pair) : Fin (sites n)→Bool :=
  Sum.elim x (fun p=>Sum.elim (q p.1).1 (q p.1).2 p.2) ∘ (index n).symm

@[simp] theorem at_data (x : Fin n→Bool) (q : Fin n→Pair) (i : Fin n) : assemble x q (data n i)=x i := by
  simp [assemble,data]
@[simp] theorem at_left (x : Fin n→Bool) (q : Fin n→Pair) (i : Fin n) (j : Fin 8) :
    assemble x q (left i j)=(q i).1 j := by simp [assemble,left]
@[simp] theorem at_right (x : Fin n→Bool) (q : Fin n→Pair) (i : Fin n) (j : Fin 8) :
    assemble x q (right i j)=(q i).2 j := by simp [assemble,right]

theorem project_assemble (x : Fin n→Bool) (q : Fin n→Pair) : project (assemble x q)=x := funext (at_data x q)

def coordinates (n : ℕ) : ((Fin n→Bool) × (Fin n→Pair)) ≃ (Fin (sites n)→Bool) where
  toFun p:=assemble p.1 p.2
  invFun y:=(project y,fun i=>(y ∘ left i,y ∘ right i))
  left_inv p:=by
    refine Prod.ext (project_assemble ..) (funext fun i=>Prod.ext ?_ ?_)
    · exact funext (at_left p.1 p.2 i)
    · exact funext (at_right p.1 p.2 i)
  right_inv y:=by
    funext i
    obtain ⟨p,rfl⟩ := (index n).surjective i
    rcases p with i|⟨i,j|j⟩
    · exact at_data ..
    · exact at_left ..
    · exact at_right ..

private theorem append_energy (F G : Formula n) (x : Fin n→Bool) :
    violations (F++G) x=violations F x+violations G x := by simp [violations]

theorem local_pair (x : Fin n→Bool) (q : Fin n→Pair) (i : Fin n) :
    violations (twin i) (assemble x q)=localEnergy (x i) (q i).1+localEnergy (!(x i)) (q i).2 := by
  have a : assemble x q ∘ first i=bits (x i) (q i).1 := by
    funext j
    induction j using Fin.cases <;> simp [first,bits]
  have b : assemble x q ∘ second i=bits (x i) (q i).2 := by
    funext j
    induction j using Fin.cases <;> simp [second,bits]
  rw [twin,append_energy]
  change HotReadout.violations (block.relabel (first i)) (assemble x q)+
    HotReadout.violations (reversed.relabel (second i)) (assemble x q)=_
  rw [relabel_energy,relabel_energy,a,b]
  exact congrArg (_+·) (reversed_energy _ _)

theorem energy (F : Formula n) (x : Fin n→Bool) (q : Fin n→Pair) :
    violations (formula F) (assemble x q)=violations F x+∑i, (localEnergy (x i) (q i).1+localEnergy (!(x i)) (q i).2) := by
  have rest (ks : List (Fin n)) :
      violations (ks.flatMap twin) (assemble x q)=
      (ks.map fun i=>localEnergy (x i) (q i).1+localEnergy (!(x i)) (q i).2).sum := by
    induction ks with
    | nil => rfl
    | cons i ks ih => simp [append_energy,local_pair,ih]
  rw [formula,append_energy,rest,←List.ofFn_eq_map,List.sum_ofFn]
  change HotReadout.violations (F.relabel (data n)) (assemble x q)+_=_
  rw [relabel_energy]
  exact congrArg (·+_) (congrArg (HotReadout.violations F) (project_assemble x q))

theorem resources (F : Formula n) : sites n=17*n ∧ (formula F).length=F.length+24*n ∧
    LocalCNF.records (formula F)=LocalCNF.records F+96*n := by
  have len (i : Fin n) : (twin i).length=24 := by
    simp [twin,reversed,ClauseSparseEliminate.gauge,CNF.relabel,ClauseRegularPad.block]
  have runs (i : Fin n) : LocalCNF.records (twin i)=96 := by
    rw [twin,LocalCNF.records_append,LocalCNF.records_relabel,LocalCNF.records_relabel]
    decide +kernel
  have total (ks : List (Fin n)) : LocalCNF.records (ks.flatMap twin)=96*ks.length := by
    induction ks with
    | nil => rfl
    | cons i ks ih => simp [runs,ih,Nat.mul_succ,Nat.add_comm]
  exact ⟨by unfold sites; omega, by simp [formula,CNF.relabel,List.length_flatMap,len,List.map_const',List.sum_replicate_nat,Nat.mul_comm],
    by simp [formula,total]⟩

end PhysicalPnp.ClauseThermalTwin
