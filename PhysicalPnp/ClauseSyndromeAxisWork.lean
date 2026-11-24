import PhysicalPnp.ClauseSyndromeAxisSolver
import PhysicalPnp.SignedCutFlowCover

/-! Indexed work of the axis decoder including the flow engine's table-copy
and scan allowance. The setup charge covers filtering coordinates, copying
the two input arrays, writing all incidence entries and numbered endpoints.
A coordinate membership scan in an arbitrary signal inspects at most r
names. Finite-index arithmetic and vector reads are elementary here. -/
namespace PhysicalPnp.ClauseSyndrome.Axis.Work

open scoped symmDiff

structure Run (α : Type*) where
  value : α
  work : ℕ

def setup (r m d : ℕ) := 12*((r+1)^2+(m+1)+(r+1)*(d*m+1)+Flow.edges d m+1)
def fitBudget (r m : ℕ) := setup r m r+SignedCutFlow.flowBound (Flow.vertices r m) (Flow.edges r m)
def roundCost (r : ℕ) := 24*(r+1)^2

def query (cs : List (Cell r)) (t : Signal r) : Run Bool :=
  let a := incidence cs t
  let f := Flow.report (atCell a)
  ⟨decide ((requests t).length≤f.value),setup r cs.length (requests t).length+SignedCutFlow.flowWork f⟩

@[simp] theorem query_value (cs : List (Cell r)) (t : Signal r) : (query cs t).value=(fit cs t).value := rfl

private theorem fit_mono (r : ℕ) {m M : ℕ} (hm : m≤M) : fitBudget r m≤fitBudget r M := by
  unfold fitBudget setup SignedCutFlow.flowBound Flow.vertices Flow.edges
  gcongr

theorem query_work (cs : List (Cell r)) (t : Signal r) : (query cs t).work≤fitBudget r cs.length := by
  have size : (requests t).length≤r := (List.length_filter_le ..).trans_eq List.length_finRange
  have flow := SignedCutFlow.flow_work_bound (Flow.graph (atCell (incidence cs t))) _ _ (Flow.distinct _ _)
  unfold query fitBudget
  apply Nat.add_le_add
  · unfold setup Flow.edges
    gcongr
  · apply flow.trans
    unfold SignedCutFlow.flowBound Flow.vertices Flow.edges
    gcongr

def pick (c : Cell r) (cs : List (Cell r)) (t : Signal r) : Run Choice :=
  let off := query cs t
  if off.value then ⟨.off,off.work⟩ else
    let left := query cs (c.left ∆ t)
    ⟨if left.value then .left else .right,off.work+left.work⟩

@[simp] theorem pick_value (c : Cell r) (cs : List (Cell r)) (t : Signal r) :
    (pick c cs t).value=(choose c cs t).value := by
  cases h : (fit cs t).value <;> simp [pick,choose,h]

theorem pick_work (c : Cell r) (cs : List (Cell r)) (t : Signal r) : (pick c cs t).work≤2*fitBudget r cs.length := by
  have off := query_work cs t
  have left := query_work cs (c.left ∆ t)
  cases h : (query cs t).value <;> simp only [pick,h,Bool.false_eq_true,if_false,if_true] <;> omega

/-- The fixed extra allowance per processed cell covers constructing the
remaining target by symmetric difference and adjoining the returned choice. -/
def measure : List (Cell r) → Signal r → Run (Option (List Choice))
  | [],t=>⟨if t=∅ then some [] else none,r+1⟩
  | c::cs,t=>
    let action := pick c cs t
    let out := measure cs (c.read action.value ∆ t)
    ⟨out.value.map (action.value::·),action.work+out.work+roundCost r⟩

theorem value (cs : List (Cell r)) (t : Signal r) : (measure cs t).value=solve cs t := by
  induction cs generalizing t with
  | nil=>rfl
  | cons c cs ih=>simp [measure,pick_value,solve_cons,ih]

def budget (r m : ℕ) := r+1+m*(2*fitBudget r m+roundCost r)

theorem bound (cs : List (Cell r)) (t : Signal r) : (measure cs t).work≤budget r cs.length := by
  induction cs generalizing t with
  | nil=>simp [measure,budget]
  | cons c cs ih=>
    have now := pick_work c cs t
    have after := ih (c.read (pick c cs t).value ∆ t)
    have up := fit_mono r (Nat.le_succ cs.length)
    simp only [measure,List.length_cons]
    calc _ ≤ 2*fitBudget r cs.length+budget r cs.length+roundCost r := by omega
         _ = r+1+(cs.length+1)*(2*fitBudget r cs.length+roundCost r) := by unfold budget; ring
         _ ≤ budget r (cs.length+1) := by unfold budget; gcongr

end PhysicalPnp.ClauseSyndrome.Axis.Work
