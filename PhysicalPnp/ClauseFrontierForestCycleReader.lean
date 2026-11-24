import PhysicalPnp.ClauseLocalBlocksTable

/-! Before preparing a clause-failure forest, a reader can check whether any
one scope of at most four names already contradicts itself. The reader
discovers scopes in the public CNF and tests the complete local truth table.
Repeated literals, empty clauses, and unrelated wider rows are allowed. -/
namespace PhysicalPnp.ClauseFrontierForestCycleReader

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseLocalAffine (Bits)
open ClauseEnergyPolynomial (Meter)
open ClauseLocalBlocks (scope label Tagged fiber literals labelMeter)
open GroundReadoutTernary (Table)
open private restore from PhysicalPnp.GroundReadoutTernary
open private locality from PhysicalPnp.ClauseLocalBlocks
open private tabulate trial trial_spec table_value table_work from PhysicalPnp.ClauseLocalBlocksTable

/-- The seed is a row actually present in the input; all conflicting rows
must have the same unordered set of names. -/
def LocalConflict (F : Formula n) := ∃r∈F,(scope r).card≤4 ∧
  ∀x : Bits n,∃c∈F,scope c=scope r ∧ c.eval x=false

private def dark : Table k → Bool
  | .leaf bit => !bit
  | .split lo hi => dark lo && dark hi

private theorem dark_iff (t : Table k) : dark t=true ↔ ∀x,t.get x=false := by
  induction t with
  | leaf b=>cases b <;> simp [dark,Table.get]
  | split lo hi ihl ihr=>
    simp only [dark,Bool.and_eq_true,ihl,ihr]
    constructor
    · rintro ⟨l,h⟩ x; cases eq : x 0 <;> simp [Table.get,eq,l,h]
    · intro all_
      exact ⟨fun x=>by simpa [Table.get] using all_ (Fin.cons false x),
        fun x=>by simpa [Table.get] using all_ (Fin.cons true x)⟩

/-- Larger tagged rows are skipped before comparing their full name sets.
The per-row allowance covers the cardinality scan and the bounded comparison. -/
private def pull (s : Finset (Fin n)) : List (Tagged n) → Meter (Formula n)
  | [] => ⟨[],1⟩
  | t::ts =>
    let rest := pull s ts
    let cs := if t.1.card≤4 && t.1=s then t.2::rest.value else rest.value
    ⟨cs,rest.work+t.1.card+48⟩

private theorem pull_value (s : Finset (Fin n)) (small : s.card≤4) (ts : List (Tagged n)) :
    (pull s ts).value=ClauseLocalBlocks.bucket ts s := by
  induction ts with
  | nil=>rfl
  | cons t ts ih=>
    by_cases eq : t.1=s
    · simp [pull,ClauseLocalBlocks.bucket,eq,small,ih]
    · simp [pull,ClauseLocalBlocks.bucket,eq,ih]

private def test (ts : List (Tagged n)) (s : Finset (Fin n)) : Meter Bool :=
  if s.card≤4 then
    let rows := pull s ts
    let keys := s.sort (·≤·)
    let table := tabulate keys.length (fun bits=>trial rows.value (restore keys bits))
    ⟨dark table.value,rows.work+table.work+2*2^keys.length+s.card+64⟩
  else ⟨false,s.card+1⟩

private theorem fiber_false (F : Formula n) (s : Finset (Fin n)) (x : Bits n) :
    (fiber F s).eval x=false ↔ ∃c∈F,scope c=s ∧ c.eval x=false := by
  simp [fiber,CNF.eval,List.all_eq_false]

private theorem test_iff (F : Formula n) (s : Finset (Fin n)) :
    (test (label F) s).value=true ↔ s.card≤4 ∧ ∀x : Bits n,∃c∈F,scope c=s ∧ c.eval x=false := by
  by_cases small : s.card≤4
  · have truth (x : Bits n) :
        (fiber F s).eval (restore (s.sort (·≤·)) (fun j=>x ((s.sort (·≤·)).get j)))=(fiber F s).eval x := by
      apply locality; intro i hi
      have mem : i∈s.sort (·≤·) := by simpa using hi
      simpa only [restore,dif_pos mem,List.get_eq_getElem] using
        congrArg x (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr mem))
    simp only [test,small,if_true,pull_value _ small,ClauseLocalBlocks.bucket_eq,table_value,dark_iff,
      Table.get_make,trial_spec,true_and]
    constructor
    · intro h x
      apply (fiber_false ..).mp
      rw [←truth x]; exact h _
    · intro h bits; exact (fiber_false ..).mpr (h _)
  · simp [test,small]

private def scan (tags : List (Tagged n)) : List (Tagged n) → Meter Bool
  | [] => ⟨false,1⟩
  | t::ts =>
    let head := test tags t.1
    if head.value then ⟨true,head.work+2⟩ else
      let rest := scan tags ts
      ⟨rest.value,head.work+rest.work+2⟩

private theorem scan_iff (F : Formula n) (ts : List (Tagged n)) :
    (scan (label F) ts).value=true ↔ ∃t∈ts,(test (label F) t.1).value=true := by
  induction ts with
  | nil=>simp [scan]
  | cons t ts ih=>
    cases h : (test (label F) t.1).value <;> simp [scan,h,ih]

def precheck (F : Formula n) : Meter Bool :=
  let tags := labelMeter F
  let out := scan tags.value.1 tags.value.1
  ⟨out.value,tags.work+out.work+1⟩

theorem precheck_iff (F : Formula n) : (precheck F).value=true ↔ LocalConflict F := by
  simp only [precheck,ClauseLocalBlocks.label_value]
  rw [scan_iff]
  simp only [test_iff,LocalConflict]
  constructor
  · rintro ⟨t,mem,small,bad⟩; obtain ⟨r,hr,rfl⟩:=List.mem_map.mp mem; exact ⟨r,hr,small,bad⟩
  · rintro ⟨r,hr,small,bad⟩; exact ⟨(scope r,r),List.mem_map.mpr ⟨r,hr,rfl⟩,small,bad⟩

theorem refuted (F : Formula n) (h : (precheck F).value=true) (x : Bits n) : F.eval x=false := by
  obtain ⟨_,_,_,all_⟩:=(precheck_iff F).mp h
  obtain ⟨c,mem,bad⟩:=all_ x
  apply Bool.eq_false_iff.mpr
  intro yes
  exact Bool.noConfusion ((List.all_eq_true.mp yes c mem).symm.trans bad.2)

private theorem pull_work (F : Formula n) (s : Finset (Fin n)) :
    (pull s (label F)).work≤1+literals F+48*F.length := by
  induction F with
  | nil=>simp [pull,label,literals]
  | cons c cs ih=>
    have sc : (scope c).card≤c.length := (List.toFinset_card_le _).trans_eq (List.length_map ..)
    simp only [label,List.map_cons,pull,List.length_cons] at ih ⊢
    change _ ≤ 1+(c.length+literals cs)+48*(cs.length+1)
    omega

private theorem subset_literals (F : Formula n) (s : Finset (Fin n)) :
    literals (fiber F s)≤literals F := by
  induction F with
  | nil=>simp [fiber,literals]
  | cons c cs ih=>by_cases eq : scope c=s <;> simp [fiber,literals,eq] at ih ⊢ <;> omega

private theorem test_work (F : Formula n) (s : Finset (Fin n)) (width : s.card≤L)
    (rows : F.length≤L) (bits : literals F≤L) : (test (label F) s).work≤500*(L+1) := by
  by_cases small : s.card≤4
  · let keys := s.sort (·≤·)
    let f := fun y=>trial (fiber F s) (restore keys y)
    have count : 2^keys.length≤16 := Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
      (show keys.length≤4 by simpa [keys] using small)
    have len : (fiber F s).length≤F.length := List.length_filter_le ..
    have lit := subset_literals F s
    have tab := table_work keys.length (1+3*(fiber F s).length+16*literals (fiber F s)) f
      (fun x=>(trial_spec _ _).2)
    have mult := tab.trans (Nat.mul_le_mul_left _ count)
    have bucket := pull_work F s
    simp only [test,small,if_true,pull_value _ small,ClauseLocalBlocks.bucket_eq]
    change (pull s (label F)).work+(tabulate keys.length f).work+2*2^keys.length+s.card+64≤_
    omega
  · simp [test,small]; omega

private theorem scan_work (F : Formula n) (ts : List (Tagged n)) (width : ∀t∈ts,t.1.card≤L)
    (rows : F.length≤L) (bits : literals F≤L) :
    (scan (label F) ts).work≤1+ts.length*(500*(L+1)+2) := by
  induction ts with
  | nil=>simp [scan]
  | cons t ts ih=>
    have h:=test_work F t.1 (width t List.mem_cons_self) rows bits
    have rest:=ih (fun t mem=>width t (List.mem_cons_of_mem _ mem))
    rw [List.length_cons,Nat.add_one_mul ts.length]
    cases hit : (test (label F) t.1).value <;> simp [scan,hit] <;> omega

/-- Indexed list/word operations include materializing every public name set,
finding its matching clauses, and traversing up to sixteen local assignments
per tested seed. Short-circuits only reduce the charge. -/
theorem precheck_work (F : Formula n) (L : ℕ) (rows : F.length≤L) (bits : literals F≤L) :
    (precheck F).work≤520*(L+1)^2 := by
  have size (t : Tagged n) (mem : t∈label F) : t.1.card≤L := by
    obtain ⟨c,hc,rfl⟩:=List.mem_map.mp mem
    have small : (scope c).card≤c.length := (List.toFinset_card_le _).trans_eq (List.length_map ..)
    exact small.trans ((List.le_sum_of_mem (xs:=F.map List.length) (List.mem_map.mpr ⟨c,hc,rfl⟩)).trans bits)
  have scan_:=scan_work F (label F) size rows bits
  have build:=ClauseLocalBlocks.label_work F L bits
  rw [show (label F).length=F.length from List.length_map ..] at scan_
  simp only [precheck,ClauseLocalBlocks.label_value]
  have pairs:=Nat.mul_le_mul_right (500*(L+1)+2) rows
  have labels:=Nat.mul_le_mul_right (2*L+4) bits
  nlinarith

end PhysicalPnp.ClauseFrontierForestCycleReader
