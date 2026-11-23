import PhysicalPnp.ClauseLocalAffine

/-! The final check reads the original candidate at an actual shared data
address for each traversed table level. A failing block stops the scan.
Include a nonlinear positive clause for which the solver tests a wrong word. -/
namespace PhysicalPnp.ClauseLocalAffine

open GroundReadoutTernary (Table)

def readTable : (t : Table r) → Bits r → Bool × ℕ
  | .leaf b,_ => (b,0)
  | .split lo hi,x =>
    let next := readTable (if x 0 then hi else lo) (Fin.tail x)
    (next.1,next.2+1)

theorem table_path (t : Table r) (x : Bits r) : readTable t x=(t.get x,r) := by
  induction t with
  | leaf => rfl
  | split a b lo hi => cases h : x 0 <;> simp [Table.get,readTable,h,lo,hi]

def validation : List (Block n)→Bits n→Bool × ℕ
  | [], _ => (true,0)
  | B::bs,x =>
    let q := readTable B.table (B.localWord x)
    if q.1 then
      let rest := validation bs x
      (rest.1,q.2+rest.2)
    else (false,q.2)

theorem validation_cost (bs : List (Block n)) (x : Bits n) :
    (validation bs x).1=validates bs x ∧ (validation bs x).2≤3*bs.length := by
  induction bs with
  | nil => exact ⟨rfl,Nat.le_refl 0⟩
  | cons B bs ih =>
    have yes := ih.1
    have size := ih.2
    have width := B.small
    cases h : B.read x
    · have off : B.table.get (B.localWord x)=false := h
      simp [validation,table_path,off,validates,h]; omega
    · have on : B.table.get (B.localWord x)=true := h
      simp [validation,table_path,on,validates,h,yes]; omega

/-- A true three-row disjunction has every point in its affine hull. -/
def disjunction : Block 2 :=
  ⟨[0,1],by decide,by decide,.split (.split (.leaf false) (.leaf true)) (.split (.leaf true) (.leaf true))⟩

theorem nonlinear_miss : Pass [disjunction] (fun _=>true) ∧ ¬disjunction.Affine ∧
    candidate (equations [disjunction])=some (fun _=>false) ∧ solve [disjunction]=none := by
  constructor
  · intro B mem; obtain rfl := List.mem_singleton.mp mem; decide +kernel
  · refine ⟨?_,?_,?_⟩
    · unfold Block.Affine Closed; decide +kernel
    · have bits : (candidate (equations [disjunction])).map (fun x=>(x 0,x 1))=some (false,false) := by decide +kernel
      obtain ⟨x,found,same⟩ := Option.map_eq_some_iff.mp bits
      rw [found]
      apply congrArg some
      funext i
      obtain ⟨a,b⟩ := Prod.mk.inj same
      fin_cases i <;> assumption
    · decide +kernel

end PhysicalPnp.ClauseLocalAffine
