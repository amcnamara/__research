import PhysicalPnp.IncidenceBagWork
import PhysicalPnp.IncidenceBagDominance

/-! Drop dominated materialized rows at every step. Each surviving row comes
from the stored candidate list. Comparisons read only the boundary bit strings. -/
namespace PhysicalPnp.IncidenceBag.Work.Pruned
open private unary_mem binary_mem forgetC_mem joined_mem from PhysicalPnp.IncidenceBagWorkTable

def below (p q : Packed v c) :=
  agree p.1.get q.1.get && (List.finRange c).all (fun j=>!p.2.get j || q.2.get j)

theorem below_iff (p q : Packed v c) : below p q=true ↔ Below (unpack p) (unpack q) := by
  simp only [below,Bool.and_eq_true,agree_eq,List.all_eq_true,List.mem_finRange,true_implies,Below,unpack]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i; cases p.2.get i <;> cases q.2.get i <;> decide

def hits (p : Packed v c) := ((List.finRange c).filter (fun i=>p.2.get i)).length

theorem hits_eq (p : Packed v c) : hits p=weight (unpack p) := by
  let flags:=(List.finRange c).filter (fun i=>p.2.get i)
  have nd:flags.Nodup := (List.nodup_finRange c).filter _
  have same : flags.toFinset=Finset.univ.filter (fun i=>p.2.get i=true) := by ext i; simp [flags]
  change flags.length=_
  rw [← List.toFinset_card_of_nodup nd,same]; rfl

def permits (r s : Packed v c) := !below r s || decide (hits s ≤ hits r)

theorem permits_iff (r s : Packed v c) :
    permits r s=true ↔ (Below (unpack r) (unpack s) → weight (unpack s) ≤ weight (unpack r)) := by
  by_cases h:Below (unpack r) (unpack s)
  · simp [permits,(below_iff ..).mpr h,hits_eq,h]
  · have off : below r s=false := Bool.eq_false_iff.mpr ((below_iff ..).not.mpr h)
    simp [permits,off,h]

def comparison (w : ℕ) := 4*rowCost w+8

def keep (old : Job (List (Packed v c))) : Job (List (Packed v c)) :=
  let rs:=old.value
  ⟨rs.filter (fun r=>rs.all (permits r)),old.work+(comparison (v+c)+1)*(rs.length+1)^2⟩

private def Displays (rs : List (Packed v c)) (s : Finset (Row v c)) :=
  ∀z,pack z∈rs ↔ z∈s

private theorem keep_correct (old : Job (List (Packed v c))) (S : Finset (Row v c))
    (ok : Displays old.value S) : Displays (keep old).value (maxima S) := by
  intro z
  simp only [keep,List.mem_filter,List.all_eq_true,permits_iff,unpack_pack,maxima,Finset.mem_filter,ok z]
  apply and_congr_right
  intro _
  constructor
  · intro h s mem
    simpa only [unpack_pack] using h (pack s) ((ok s).mpr mem)
  · intro h s mem
    exact h (unpack s) ((ok _).mp (by simpa using mem))

def report : Term v c→Job (List (Packed v c))
  | .leaf=>⟨[pack (nilBits,nilBits)],1⟩
  | .newVar t=>keep (unary (report t) varOut)
  | .newClause t=>keep (unary (report t) clauseOut)
  | .literal i j s t=>keep (unary (report t) (literalOut i j s))
  | .forgetVar t=>keep (unary (report t) forgetV)
  | .forgetClause t=>keep (unary (report t) forgetC)
  | .join l r=>keep (binary (report l) (report r))
  | .permute σ τ t=>keep (unary (report t) (permOut σ τ))

theorem distinct (t : Term v c) : (report t).value.Nodup := by
  cases t with
  | leaf=>simp [report]
  | _=>exact (compact_nodup ..).filter _

theorem table_eq (t : Term v c) (z : Row v c) : pack z∈(report t).value ↔ z∈(tree t).pruned := by
  suffices h : Displays (report t).value (tree t).pruned from h z
  clear z
  induction t with
  | leaf=>intro z; simp [report,tree,Tree.pruned,pack_inj]
  | newVar t ih=>
    unfold Displays at ih
    apply keep_correct; intro z
    simp only [unary_mem,ih,tree,addValues,Finset.mem_image,Finset.mem_product,Finset.mem_univ,
      true_and,varOut,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro ⟨r,mem,h|h⟩
      · exact ⟨(false,r),mem,h.symm⟩
      · exact ⟨(true,r),mem,h.symm⟩
    · rintro ⟨⟨b,r⟩,mem,rfl⟩; exact ⟨r,mem,by cases b <;> simp⟩
  | newClause t ih=>
    unfold Displays at ih
    apply keep_correct; intro z; simp [unary_mem,ih,tree,clauseOut,eq_comm (a:=z)]
  | literal i j s t ih=>
    unfold Displays at ih
    apply keep_correct; intro z; simp [unary_mem,ih,tree,literalOut,eq_comm (a:=z)]
  | forgetVar t ih=>
    unfold Displays at ih
    apply keep_correct; intro z; simp [unary_mem,ih,tree,forgetV,eq_comm (a:=z)]
  | permute σ τ t ih=>
    unfold Displays at ih
    apply keep_correct; intro z; simp [unary_mem,ih,tree,permOut,Order.equiv,eq_comm (a:=z)]; rfl
  | forgetClause t ih=>
    unfold Displays at ih
    apply keep_correct; intro z
    simp only [unary_mem,ih,forgetC_mem,tree,Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨r,m,h,e⟩; exact ⟨r,⟨m,h⟩,e.symm⟩
    · rintro ⟨r,⟨m,h⟩,e⟩; exact ⟨r,m,h,e.symm⟩
  | join l r il ir=>
    unfold Displays at il ir
    apply keep_correct; intro z
    simp only [binary_mem,il,ir,joined_mem,tree,compatible,Finset.mem_image,Finset.mem_filter,Finset.mem_product]
    constructor
    · rintro ⟨a,ma,b,mb,h,e⟩; exact ⟨(a,b),⟨⟨ma,mb⟩,h⟩,e.symm⟩
    · rintro ⟨⟨a,b⟩,⟨⟨ma,mb⟩,h⟩,e⟩; exact ⟨a,ma,b,mb,h,e.symm⟩

theorem row_count (t : Term v c) : (report t).value.length=(tree t).pruned.card := by
  classical
  let rows:=(report t).value
  have inj : Function.Injective (unpack : Packed v c→_) := by intro a b e; simpa using congrArg pack e
  have nd : (rows.map unpack).Nodup := (distinct t).map inj
  have e : (rows.map unpack).toFinset=(tree t).pruned := by
    ext z; simp only [List.mem_toFinset,List.mem_map]; rw [← table_eq t z]
    constructor
    · rintro ⟨p,h,rfl⟩; simpa [rows] using h
    · intro h; exact ⟨pack z,h,unpack_pack z⟩
  calc (report t).value.length=(rows.map unpack).length := by simp [rows]
    _=(rows.map unpack).toFinset.card := (List.toFinset_card_of_nodup nd).symm
    _=(tree t).pruned.card := congrArg Finset.card e

def read (t : Term 0 0) : Job Bool :=
  let table:=report t
  let flag:=member (rowCost 0) (pack (nilBits,nilBits)) table.value
  ⟨flag.value,table.work+flag.work⟩

theorem read_value (t : Term 0 0) : (read t).value=verdict (tree t) := by
  apply Bool.eq_iff_iff.mpr; simp [read,verdict,table_eq,root_exact]

end PhysicalPnp.IncidenceBag.Work.Pruned
