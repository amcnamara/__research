import PhysicalPnp.ClauseFrontierAffineMixed
import PhysicalPnp.ClauseRepairRawWork

/-! Explicit Gaussian calls, equation counts, indexed Gaussian work, and
original-assignment traversal after substituting the local tables. The raw
parser and grouping of the public clause scopes are separate preparation
steps. The search below charges the actual branches taken. -/
namespace PhysicalPnp.ClauseFrontierAffine.Work

open ClauseLocalAffine
open ClauseLocalAffineWork (gaussianBound gaussian_mono gaussian_work candidateReport)
open LocalReferenceSpin (Formula)

structure Fits (n : ℕ) where
  generators : List (Data n)
  calls : ℕ
  widest : ℕ
  work : ℕ

def build (rows : List (Scope n)) : List (Fin n) → Fits n
  | [] => ⟨[],0,0,1⟩
  | i::todo =>
    let child := build ({i}::rows) todo
    let equations := probeRows rows i
    let fit := candidateReport equations
    let kept := match fit.value with
      | none => child.generators
      | some g => g::child.generators
    ⟨kept,child.calls+1,max equations.length child.widest,
      child.work+fit.work+4*equations.length+8⟩

theorem build_spec (rows : List (Scope n)) (todo : List (Fin n)) :
    (build rows todo).generators=directions rows todo ∧
    (build rows todo).calls=todo.length ∧ (build rows todo).widest≤rows.length+todo.length ∧
    (build rows todo).work≤1+todo.length*(gaussianBound n (rows.length+todo.length)+4*(rows.length+todo.length)+8) := by
  induction todo generalizing rows with
  | nil => simp [build,directions]
  | cons i todo ih =>
    obtain ⟨value,calls,width,work⟩ := ih ({i}::rows)
    have len : (probeRows rows i).length=rows.length+1 := by simp [probeRows]
    have grow : (probeRows rows i).length≤rows.length+(i::todo).length := by simp [len]
    have job := (gaussian_work (probeRows rows i)).trans (gaussian_mono n grow)
    have same : ({i}::rows).length+todo.length=rows.length+(i::todo).length := by simp; omega
    rw [same] at width work
    refine ⟨?_,by simpa [build] using calls,
      by simpa only [build,max_le_iff] using And.intro grow width,?_⟩
    · simp only [build,directions,gaussian,value]
      cases (candidateReport (probeRows rows i)).value <;> rfl
    · change (build ({i}::rows) todo).work+(candidateReport (probeRows rows i)).work+4*(probeRows rows i).length+8≤_
      change _≤1+(todo.length+1)*_
      rw [Nat.add_mul todo.length 1,one_mul]
      omega

structure Scanned (n : ℕ) where
  trace : Report n
  work : ℕ

def walk (F : Formula n) : List (Data n) → Data n → Scanned n
  | [],x =>
    let ok := ClauseRepairRawWork.check x.get F
    ⟨⟨if ok.value then some x else none,1⟩,ok.work+2⟩
  | g::gs,x =>
    let left := walk F gs x
    match left.trace.result with
    | some _ => ⟨left.trace,left.work+2⟩
    | none =>
      let right := walk F gs (plus x g)
      ⟨⟨right.trace.result,left.trace.tested+right.trace.tested⟩,left.work+right.work+4*n+5⟩

theorem walk_value (F : Formula n) (gs : List (Data n)) (x : Data n) :
    (walk F gs x).trace=scan F gs x := by
  induction gs generalizing x with
  | nil => simp [walk,scan,(ClauseRepairRawWork.check_spec F x.get).1]
  | cons g gs ih =>
    simp only [walk,scan,ih]; cases (scan F gs x).result <;> rfl

def perLeaf (F : Formula n) := 2*LocalCNF.records F+4*n+8

theorem walk_work (F : Formula n) (gs : List (Data n)) (x : Data n) :
    (walk F gs x).work+(4*n+5)≤2^gs.length*perLeaf F := by
  induction gs generalizing x with
  | nil =>
    have h := (ClauseRepairRawWork.check_spec F x.get).2
    simp only [walk,List.length_nil,pow_zero,one_mul,perLeaf]; omega
  | cons g gs ih =>
    have h := ih x
    have k := ih (plus x g)
    simp only [walk,List.length_cons,pow_succ,Nat.mul_right_comm (2^gs.length) 2 (perLeaf F)]
    split <;> (try dsimp only) <;> omega

/-- A metered invocation from the extracted equations and identified nonlinear
sites. The latter two values are supplied once, outside the Gaussian ledger. -/
structure Search (n : ℕ) where
  result : Report n
  gaussianCalls : ℕ
  largestSystem : ℕ
  searchWork : ℕ

def search (F : Formula n) (es : List (Equation n)) (sites : List (Fin n)) : Search n :=
  let initial := candidateReport es
  match initial.value with
  | none => ⟨⟨none,0⟩,1,es.length,initial.work+2⟩
  | some o =>
    let fits := build (lhs es) sites
    let visited := walk F fits.generators o
    ⟨visited.trace,fits.calls+1,max es.length fits.widest,
      initial.work+fits.work+visited.work+2*es.length+5⟩

def evaluate (F : Formula n) := search F (constraints F) (exposed F)

theorem evaluate_value (F : Formula n) : (evaluate F).result=projected F := by
  simp only [evaluate,search,projected,gaussian]
  cases (candidateReport (constraints F)).value <;> simp only [walk_value,(build_spec ..).1]

def budget (n e u records : ℕ) :=
  gaussianBound n e+(1+u*(gaussianBound n (e+u)+4*(e+u)+8))+
  2^u*(2*records+4*n+8)+2*e+5

theorem search_budget (F : Formula n) (es : List (Equation n)) (sites : List (Fin n)) :
    let r := search F es sites
    r.gaussianCalls≤sites.length+1 ∧ r.largestSystem≤es.length+sites.length ∧
      r.searchWork≤budget n es.length sites.length (LocalCNF.records F) := by
  obtain ⟨val,calls,width,cost⟩ := build_spec (lhs es) sites
  have len : (lhs es).length=es.length := List.length_map ..
  rw [len] at width cost
  have job := gaussian_work es
  unfold search; dsimp only; split
  · dsimp only
    refine ⟨by omega,by omega,?_⟩
    unfold budget; omega
  · rename_i o h
    dsimp only; rw [calls]
    refine ⟨le_rfl,max_le (Nat.le_add_right ..) width,?_⟩
    have visited := walk_work F (build (lhs es) sites).generators o
    have depth := directions_length (lhs es) sites
    rw [←val] at depth
    have spend := Nat.mul_le_mul_right (perLeaf F) (Nat.pow_le_pow_right (by decide : 0<2) depth)
    unfold perLeaf at visited spend
    unfold budget; omega

theorem budget_mono (n : ℕ) {e f u v r t : ℕ} (h : e≤f) (k : u≤v) (l : r≤t) :
    budget n e u r≤budget n f v t := by
  have a := gaussian_mono n h
  have b := gaussian_mono n (Nat.add_le_add h k)
  unfold budget; gcongr; decide

theorem mixed (n : ℕ) (ans : Bool) :
    let F := Mixed.formula n ans
    (evaluate F).gaussianCalls≤5 ∧ (evaluate F).largestSystem≤8*F.length+4 ∧
    (evaluate F).searchWork≤budget (Mixed.width n) (8*F.length) 4 (LocalCNF.records F) := by
  let F := Mixed.formula n ans
  have sites := Mixed.exposed_length n ans
  have eqs := constraints_size F
  obtain ⟨calls,sys,work⟩ := search_budget F (constraints F) (exposed F)
  exact ⟨calls.trans (Nat.add_le_add_right sites 1),sys.trans (Nat.add_le_add eqs sites),
    work.trans (budget_mono _ eqs sites le_rfl)⟩

end PhysicalPnp.ClauseFrontierAffine.Work
