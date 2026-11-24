import PhysicalPnp.VerifierMaskHornRecovery
import PhysicalPnp.ClauseRepairRawWork

/-! A dense-vector implementation of one Horn propagation. Each literal test
uses a numbered array read and a sign comparison. The charge for setting a
new site allows copying the entire vector. -/
namespace PhysicalPnp.VerifierMaskHornRecovery.Dense

open Std.Sat
open ClauseEnergyPolynomial (Meter)
open ClauseRepairRawWork (readClause readClause_spec)
open HistoryWriter.Horn (counted positives)
open private bits from PhysicalPnp.HistoryHornSolver

def firstBad (x : Bits n) : CNF (Fin n)→Meter (Option (CNF.Clause (Fin n)))
  | []=>⟨none,1⟩
  | c::cs=>
    let row:=readClause x c
    if row.value then
      let tail:=firstBad x cs
      ⟨tail.value,row.work+tail.work+1⟩
    else ⟨some c,row.work+1⟩

theorem first_spec (x : Bits n) (F : CNF (Fin n)) :
    (firstBad x F).value=F.find? (fun c=> !(c.eval x)) ∧
      (firstBad x F).work≤2*LocalCNF.records F+1 := by
  induction F with
  | nil=>exact ⟨rfl,Nat.le_refl 1⟩
  | cons c cs ih=>
    have row:=readClause_spec c x
    cases h : c.eval x <;> simp only [firstBad,row.1,h,Bool.false_eq_true,if_false,if_true,
      List.find?_cons,Bool.not_false,Bool.not_true,ih.1,true_and] <;>
      change _≤2*(1+c.length+LocalCNF.records cs)+1 <;> omega

def firstPositive : CNF.Clause (Fin n)→Meter (Option (Fin n))
  | []=>⟨none,1⟩
  | (i,b)::cs=>if b then ⟨some i,1⟩ else
      let tail:=firstPositive cs
      ⟨tail.value,tail.work+1⟩

theorem positive_spec (c : CNF.Clause (Fin n)) :
    (firstPositive c).value=(positives c).head? ∧ (firstPositive c).work≤c.length+1 := by
  induction c with
  | nil=>exact ⟨rfl,Nat.le_refl 1⟩
  | cons l c ih=>
    obtain ⟨i,b⟩:=l
    cases b with
    | false=>exact ⟨by simpa [firstPositive,positives] using ih.1,by change (firstPositive c).work+1≤c.length+1+1; omega⟩
    | true=>simp [firstPositive,positives]

def propagate (F : CNF (Fin n)) : ℕ→Vector Bool n→Meter (Option (Vector Bool n))
  | 0,_=>⟨none,1⟩
  | t+1,x=>
    let scan:=firstBad x.get F
    match scan.value with
    | none=>⟨some x,scan.work+1⟩
    | some c=>
      let choice:=firstPositive c
      match choice.value with
      | none=>⟨none,scan.work+choice.work+2⟩
      | some i=>
        let tail:=propagate F t (x.set i.val true)
        ⟨tail.value,scan.work+choice.work+n+tail.work+3⟩

def vector (s : Finset (Fin n)) := Vector.ofFn (bits s)

@[simp] theorem vector_get (s : Finset (Fin n)) : (vector s).get=bits s :=
  funext (fun i=>Vector.getElem_ofFn i.isLt)

@[simp] theorem vector_empty : vector (∅ : Finset (Fin n))=Vector.replicate n false := by
  apply Vector.ext; intro j hj; simp [vector,bits]

theorem vector_insert (s : Finset (Fin n)) (i : Fin n) :
    vector (insert i s)=(vector s).set i.val true := by
  apply Vector.ext; intro j hj
  by_cases e : i.val=j
  · subst j; simp [vector,bits]
  · have ne : (⟨j,hj⟩ : Fin n)≠i := fun h=>e (congrArg Fin.val h.symm)
    simp [vector,bits,e,ne]

theorem propagate_value (F : CNF (Fin n)) (t : ℕ) (s : Finset (Fin n)) :
    (propagate F t (vector s)).value=(counted F t s).1.map vector := by
  induction t generalizing s with
  | zero=>rfl
  | succ t ih=>
    rw [propagate,counted,(first_spec ..).1,vector_get]
    cases f : F.find? (fun c=> !(c.eval (bits s))) with
    | none=>rfl
    | some c=>
      simp only [ (positive_spec c).1]
      cases p : (positives c).head? with
      | none=>rfl
      | some i=>exact (congrArg (fun v=>(propagate F t v).value) (vector_insert s i).symm).trans (ih _)

private theorem mem_records (F : CNF α) (c : CNF.Clause α) (h : c∈F) : c.length≤LocalCNF.records F := by
  induction F with
  | nil=>contradiction
  | cons d ds ih=>
    change _≤1+d.length+LocalCNF.records ds
    rcases List.mem_cons.mp h with eq|later
    · subst c; omega
    · have v:=ih later; omega

/-- One propagation pass requires at most three units per input record
and n units for a vector copy, plus five fixed steps. -/
theorem propagate_work (F : CNF (Fin n)) (t : ℕ) (x : Vector Bool n) :
    (propagate F t x).work≤1+t*(3*LocalCNF.records F+n+5) := by
  induction t generalizing x with
  | zero=>simp [propagate]
  | succ t ih=>
    have scan:=first_spec x.get F
    rw [propagate,Nat.succ_mul]
    cases f : (firstBad x.get F).value with
    | none=>simp only; omega
    | some c=>
      have member:=List.mem_of_find?_eq_some (scan.1.symm.trans f)
      have len:=mem_records F c member
      have pick:=(positive_spec c).2
      cases k : (firstPositive c).value with
      | none=>simp only [k]; omega
      | some i=>have tail:=ih (x.set i.val true); simp only [k]; omega

end PhysicalPnp.VerifierMaskHornRecovery.Dense
