import PhysicalPnp.ClausePureRepair
import PhysicalPnp.ClauseEnergyPolynomialCost

/-! Sequential polarity census with two flags per dense variable. The
work charge even allows a full length-n vector copy on a flag update. -/
namespace PhysicalPnp.ClausePureRepair

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseEnergyPolynomial (Meter)

private abbrev Flags (n : ℕ) := Vector (Bool×Bool) n
private def seen (b : Bool) (s : Bool×Bool) := if b then s.2 else s.1

private def mark (v : Flags n) (l : Fin n×Bool) : Flags n :=
  let old := v.get l.1
  v.set l.1.val (old.1 || !l.2,old.2 || l.2) l.1.isLt

private theorem mark_at (v : Flags n) (l : Fin n×Bool) (i : Fin n) (b : Bool) :
    seen b ((mark v l).get i)=(seen b (v.get i) || (l==(i,b))) := by
  obtain ⟨j,t⟩ := l
  by_cases eq : j=i
  · subst i
    cases b <;> cases t <;> simp [mark,seen,Vector.get]
  · have neq : j.val≠i.val := fun h => eq (Fin.ext h)
    have no : ((j,t)==(i,b))=false := by simpa using (show ¬(j,t)=(i,b) from fun h => eq (congrArg Prod.fst h))
    simp [mark,Vector.get,neq,Ne.symm neq,no]

private def censusRow : CNF.Clause (Fin n) → Flags n → Meter (Flags n)
  | [],v => ⟨v,1⟩
  | l::ls,v => let r := censusRow ls (mark v l); ⟨r.value,r.work+n+8⟩

private theorem row_seen (c : CNF.Clause (Fin n)) (v : Flags n) (i : Fin n) (b : Bool) :
    seen b ((censusRow c v).value.get i)= (seen b (v.get i) || c.contains (i,b)) := by
  induction c generalizing v with
  | nil => simp [censusRow]
  | cons l ls ih =>
    have flip : (l==(i,b))=decide ((i,b)=l) := by
      by_cases same : l=(i,b)
      · subst l; simp
      · simp [same,Ne.symm same]
    simp [censusRow,ih,mark_at,Bool.or_assoc,List.contains_cons,flip]

private theorem row_work (c : CNF.Clause (Fin n)) (v : Flags n) :
    (censusRow c v).work=(n+8)*c.length+1 := by
  induction c generalizing v with
  | nil => simp [censusRow]
  | cons l ls ih => simp [censusRow,ih,Nat.mul_add]; omega

private def census : Formula n → Flags n → Meter (Flags n)
  | [],v => ⟨v,1⟩
  | c::F,v =>
    let r := censusRow c v
    let tail := census F r.value
    ⟨tail.value,r.work+tail.work+2⟩

private theorem census_seen (F : Formula n) (v : Flags n) (i : Fin n) (b : Bool) :
    seen b ((census F v).value.get i)= (seen b (v.get i) || occurs F i b) := by
  induction F generalizing v with
  | nil => simp [census,occurs]
  | cons c F ih => simp only [census,ih,row_seen,occurs,List.any_cons,Bool.or_assoc]

private theorem census_work (F : Formula n) (v : Flags n) :
    (census F v).work≤(n+8)*LocalCNF.records F+1 := by
  induction F generalizing v with
  | nil => simp [census,LocalCNF.records]
  | cons c F ih =>
    have bound := ih (censusRow c v).value
    simp only [census,row_work,LocalCNF.records,List.map_cons,List.sum_cons,Nat.mul_add,Nat.mul_one] at bound ⊢
    omega

def censusReport (F : Formula n) : Meter (Vector (Option Bool) n) :=
  let counts := census F (Vector.replicate n (false,false))
  ⟨counts.value.map (fun s => choose s.1 s.2), counts.work+4*n+2⟩

theorem census_value (F : Formula n) : (censusReport F).value=table F := by
  apply Vector.ext
  intro j hj
  let i : Fin n := ⟨j,hj⟩
  have entry (b : Bool) : seen b ((census F (Vector.replicate n (false,false))).value.get i)=occurs F i b := by
    rw [census_seen]
    cases b <;> simp [seen,Vector.get]
  change ((census F _).value.map _)[j]=(Vector.ofFn (pin F))[j]
  simp only [Vector.getElem_map,Vector.getElem_ofFn]
  exact congrArg₂ choose (entry false) (entry true)

theorem census_budget (F : Formula n) :
    (censusReport F).work≤(n+8)*LocalCNF.records F+4*n+3 := by
  have h := census_work F (Vector.replicate n (false,false))
  simp only [censusReport]
  omega

end PhysicalPnp.ClausePureRepair
