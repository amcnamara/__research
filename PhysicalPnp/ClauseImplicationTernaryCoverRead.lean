import PhysicalPnp.ClauseImplicationTernaryCover
import Mathlib.Data.List.ProdSigma

/-! Project an already materialized ternary table on two named sites. The
absence of the true/false row implies the directed implication between those
sites. On the covered cycle this recovers each missing public binary edge. -/
namespace PhysicalPnp.ClauseImplicationTernaryCover

open ClauseLocalAffine (Bits Block)
open ClauseLocalBlocks (groups scope fiber)
open LocalReferenceSpin (Formula)
open private extension from PhysicalPnp.ClauseAffineFixedPoint

def possible (B : Block n) (i j : Fin B.address.length) (a b : Bool) :=
  (Transmission.assignments B.address.length).any fun y=>
    B.table.get y && ((y i==a) && (y j==b))

theorem possible_iff (B : Block n) (i j : Fin B.address.length) (a b : Bool) :
    possible B i j a b=true ↔ ∃x : Bits n,B.read x=true ∧ x (B.address.get i)=a ∧ x (B.address.get j)=b := by
  simp only [possible,List.any_eq_true,Transmission.mem_assignments,true_and,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨y,ok,p,q⟩
    obtain ⟨x,h⟩ := extension B y
    exact ⟨x,(congrArg B.table.get h).trans ok,(congrFun h i).trans p,(congrFun h j).trans q⟩
  · rintro ⟨x,ok,p,q⟩
    exact ⟨B.localWord x,ok,p,q⟩

private def atName (B : Block n) (u : Fin n) (present : u∈B.address) : Fin B.address.length :=
  ⟨B.address.idxOf u,List.idxOf_lt_length_iff.mpr present⟩

def named (B : Block n) (u v : Fin n) (a b : Bool) :=
  if uPresent : u∈B.address then
    if vPresent : v∈B.address then possible B (atName B u uPresent) (atName B v vPresent) a b
    else false
  else false

theorem named_iff (B : Block n) (u v : Fin n) (hu : u∈B.address) (hv : v∈B.address) (a b : Bool) :
    named B u v a b=true ↔ ∃x : Bits n,B.read x=true ∧ x u=a ∧ x v=b := by
  simp only [named,dif_pos hu,dif_pos hv,possible_iff,atName,List.idxOf_get]

def blockEdges (B : Block n) : List (Fin n × Fin n) :=
  (B.address.product B.address).filter (fun e=>decide (e.1≠e.2) && !(named B e.1 e.2 true false))

theorem blockEdges_iff (B : Block n) (u v : Fin n) :
    (u,v)∈blockEdges B ↔ u∈B.address ∧ v∈B.address ∧ u≠v ∧ named B u v true false=false := by
  simp [blockEdges,List.mem_product,and_assoc]

def detect (F : Formula n) := (groups F).flatMap blockEdges

theorem detect_sound (F : Formula n) (narrow : ClauseLocalBlocks.Narrow F) (x : Bits n) (sat : F.eval x=true)
    (u v : Fin n) (hit : (u,v)∈detect F) : x u=true → x v=true := by
  obtain ⟨B,hB,edge⟩ := List.mem_flatMap.mp hit
  obtain ⟨hu,hv,_,no⟩ := (blockEdges_iff B u v).mp edge
  intro on
  cases out : x v with
  | true => rfl
  | false =>
    have val := (ClauseLocalBlocks.exact F narrow x).mpr sat B hB
    have yes := (named_iff B u v hu hv true false).mpr ⟨x,val,on,out⟩
    exact Bool.noConfusion (no.symm.trans yes)

/-- Each ordered pair reads at most eight Boolean rows. -/
theorem row_queries (B : Block n) :
    B.address.length^2*(Transmission.assignments B.address.length).length≤72 := by
  calc
    _ ≤ 3^2*8 := Nat.mul_le_mul (Nat.pow_le_pow_left B.small 2) (ClauseLocalAffine.local_budget B).1
    _ = 72 := rfl

def wireScope (i : Fin 3) := scope (leftClause (fromSite i) (toSite i) (spare i) true)

private theorem gate_size : ∀i : Fin 3,(wireScope i).card≤3 := by decide +kernel

/-- This is the actual block produced by grouping the two raw ternary records. -/
def gate (i : Fin 3) : Block 6 := ClauseLocalBlocks.build (wireScope i) (gate_size i) (fiber control (wireScope i))

theorem gate_mem (i : Fin 3) : gate i∈groups control := by
  have val : ∀i : Fin 3,leftClause (fromSite i) (toSite i) (spare i) true∈control := by decide +kernel
  exact (ClauseLocalBlocks.group_mem control _).mpr
    ⟨_,(ClauseLocalBlocks.key_mem control _).mpr ⟨_,val i,rfl⟩,_,rfl⟩

private theorem gate_names (i : Fin 3) : fromSite i∈(gate i).address ∧ toSite i∈(gate i).address := by
  have val : ∀i : Fin 3,fromSite i∈wireScope i ∧ toSite i∈wireScope i := by decide +kernel
  change _∈(wireScope i).sort _ ∧ _∈(wireScope i).sort _
  simpa using val i

theorem gate_read (i : Fin 3) (x : Bits 6) : (gate i).read x=(!x (fromSite i) || x (toSite i)) := by
  have actual : ∀i : Fin 3,∀x : Bits 6,(fiber control (wireScope i)).eval x=
      (cover (fromSite i) (toSite i) (spare i)).eval x := by decide +kernel
  exact (ClauseLocalBlocks.build_read control _ _ x).trans ((actual i x).trans (cover_eval ..))

/-- The four pair queries yield precisely the truth table of the directed
implication. They work on the stored local rows and inspect no literal signs. -/
theorem gate_projection (i : Fin 3) (a b : Bool) :
    named (gate i) (fromSite i) (toSite i) a b=(!a || b) := by
  obtain ⟨first,second⟩ := gate_names i
  have ne : ∀i : Fin 3,fromSite i≠toSite i := by decide +kernel
  apply Bool.eq_iff_iff.mpr
  rw [named_iff _ _ _ first second]
  constructor
  · rintro ⟨x,read,p,q⟩; simpa [gate_read,p,q] using read
  · intro permitted
    let x : Bits 6 := Function.update (fun _=>a) (toSite i) b
    have p : x (fromSite i)=a := Function.update_of_ne (ne i) ..
    have q : x (toSite i)=b := Function.update_self ..
    exact ⟨x,by simpa only [gate_read,p,q] using permitted,p,q⟩

/-- The same two-coordinate observation on the parity hull admits all four
outcomes. This holds for every emitted control block and every distinct pair. -/
theorem hull_projection (B : Block 6) (member : B∈groups control) (i j : Fin B.address.length)
    (distinct : i≠j) (a b : Bool) :
    ∃y,ClauseLocalAffine.Hull B.table.get y ∧ y i=a ∧ y j=b := by
  let y : Bits B.address.length := Function.update (fun _=>a) j b
  exact ⟨y,every_local_hull B member y,Function.update_of_ne distinct ..,Function.update_self ..⟩

theorem cycle_recovered (i : Fin 3) : (fromSite i,toSite i)∈detect control := by
  obtain ⟨u,v⟩ := gate_names i
  have ne : ∀i : Fin 3,fromSite i≠toSite i := by decide +kernel
  exact List.mem_flatMap.mpr ⟨_,gate_mem i,(blockEdges_iff ..).mpr ⟨u,v,ne i,gate_projection i true false⟩⟩

end PhysicalPnp.ClauseImplicationTernaryCover
