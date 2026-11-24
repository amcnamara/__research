import PhysicalPnp.ClauseCubicGaugeMeasurements
import PhysicalPnp.ClauseCubicGaugeMonomials
import PhysicalPnp.ClauseCubicCutFaces

/-! Recover a minimizing assignment in the original Boolean coordinates.
The second entry point takes only the bank of rounded pin readings. Its
physical premise is used to interpret the output against the unknown formula. -/

namespace PhysicalPnp.ClauseCubicGauge

open LocalReferenceSpin (Formula)
open ClauseThermalPinTomography (WidthAtMost)
open ClauseThermalPinReconstruction.ArrayDecoder (Bank sample recover)
open ClauseWalsh (Terms evaluate)
open ClauseWalshTemplate (records)

structure Optimum (n : ℕ) where
  assignment : Vector Bool n
  score : ℤ
  deriving DecidableEq, Repr

abbrev view (v : Vector Bool n) : Bits n := fun i=>v[i.val]

/-- The displayed score is measured in Walsh units, eight per failed clause. -/
def minimizeInFrame (ts : Terms n) (g : Vector Bool n) : Optimum n :=
  let ordinary := monomials ts (view g)
  let chosen := ClauseCubicCut.minimum (ClauseCubicCut.split ordinary)
  let restored := Vector.ofFn (switch (view g) chosen)
  ⟨restored,evaluate (view restored) ts⟩

theorem minimizeInFrame_best (ts : Terms n) (small : Cubic ts) (g : Vector Bool n)
    (ok : Submodular (fun x=>evaluate (switch (view g) x) ts)) (x : Bits n) :
    evaluate (view (minimizeInFrame ts g).assignment) ts≤evaluate x ts := by
  let p := monomials ts (view g)
  have sem : Submodular (fun x=>ClauseEnergyPolynomial.evaluate x p) := by
    simpa only [p,monomials_eval] using ok
  have valid := ClauseCubicCut.recognize_split_of_submodular p (monomials_cubic ts (view g) small)
    (monomials_distinct ts (view g)) sem
  have best := ClauseCubicCut.optimal _ valid (switch (view g) x)
  simp only [ClauseCubicCut.split_energy,p,monomials_eval,switch_twice] at best
  have vector (a : Bits n) : view (Vector.ofFn a)=a := by funext i; simp [view]
  simpa only [minimizeInFrame,vector] using best

def widthCheck (F : Formula n) : Bool := F.all (fun c=>c.length≤3)

theorem widthCheck_eq (F : Formula n) : widthCheck F=true ↔ WidthAtMost F 3 := by
  simp [widthCheck,WidthAtMost]

def optimize (F : Formula n) : Option (Optimum n) :=
  if widthCheck F then
    let ts := records F
    (findGauge ts).map (minimizeInFrame ts)
  else none

def optimizeBank (buf : Bank n) : Option (Optimum n) :=
  (bankGauge buf).map (fun g=>minimizeInFrame (recover buf) g)

def HasGauge (F : Formula n) : Prop :=
  ∃g,Submodular (fun x=>(EqualityChainCut.violations (switchedFormula g F) x:ℤ))

def Correct (F : Formula n) (r : Optimum n) : Prop :=
  r.score = 8*(EqualityChainCut.violations F (view r.assignment):ℤ) ∧
  ∀x, EqualityChainCut.violations F (view r.assignment) ≤ EqualityChainCut.violations F x

theorem optimize_returns (F : Formula n) : (∃r,optimize F=some r) ↔ WidthAtMost F 3 ∧ HasGauge F := by
  by_cases width : widthCheck F=true
  · have w := (widthCheck_eq F).mp width
    simp only [optimize,width,if_true,w,true_and]
    rw [HasGauge,←formulaGauge_complete F w]
    cases eq : findGauge (records F) <;> simp [formulaGauge,eq]
  · simp [optimize,width,←widthCheck_eq]

private theorem record_correct (F : Formula n) (ts : Terms n) (small : Cubic ts) (g : Vector Bool n)
    (ok : Submodular (fun x=>evaluate (switch (view g) x) ts))
    (val : ∀x,evaluate x ts=8*(EqualityChainCut.violations F x:ℤ)) :
    Correct F (minimizeInFrame ts g) := by
  refine ⟨val _,fun x=>?_⟩
  have best := minimizeInFrame_best ts small g ok x
  simp only [val] at best
  omega

theorem optimize_correct (F : Formula n) (r : Optimum n) (hit : optimize F=some r) : Correct F r := by
  unfold optimize at hit
  split at hit
  · rename_i good
    obtain ⟨g,got,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact record_correct F _ (records_cubic F) g (findGauge_sound _ (records_cubic F) g got)
      (ClauseWalshTemplate.exact F ((widthCheck_eq F).mp good))
  · contradiction

private theorem measured_val (F : Formula n) (width : WidthAtMost F 3) (read : Support n→ℚ)
    (close : Close F read) (x : Bits n) :
    evaluate x (recover (sample read))=8*(EqualityChainCut.violations F x:ℤ) := by
  have perm := ClauseThermalPinReconstruction.ArrayDecoder.recover_perm F width read close
  have eq : evaluate x (recover (sample read))=evaluate x (records F) :=
    (perm.map (fun p : ClauseWalsh.Term n=>p.2*ClauseWalsh.character p.1 x)).sum_eq
  exact eq.trans (ClauseWalshTemplate.exact F width x)

theorem optimizeBank_returns (F : Formula n) (width : WidthAtMost F 3) (read : Support n→ℚ)
    (close : Close F read) : (∃r,optimizeBank (sample read)=some r) ↔ HasGauge F := by
  rw [HasGauge,←formulaGauge_complete F width]
  cases h : formulaGauge F <;> simp [optimizeBank,bankGauge_eq F width read close,h]

theorem optimizeBank_correct (F : Formula n) (width : WidthAtMost F 3) (read : Support n→ℚ)
    (close : Close F read) (r : Optimum n) (hit : optimizeBank (sample read)=some r) : Correct F r := by
  obtain ⟨g,got,rfl⟩ := Option.map_eq_some_iff.mp hit
  have gauge := formulaGauge_sound F width g ((bankGauge_eq F width read close).symm.trans got)
  have perm := ClauseThermalPinReconstruction.ArrayDecoder.recover_perm F width read close
  have small : Cubic (recover (sample read)) := fun t ht=>records_cubic F t (perm.mem_iff.mp ht)
  have sm : Submodular (fun x=>evaluate (switch (view g) x) (recover (sample read))) := by
    simp only [measured_val F width read close,←switch_formula_violations]
    exact (submodular_scale _ (by decide)).mpr gauge
  exact record_correct F _ small g sm (measured_val F width read close)

/-- A nonzero returned optimum proves unsatisfiability; zero gives an original
file witness. A missing output means the recognized class was not reached. -/
theorem score_zero (F : Formula n) (r : Optimum n) (correct : Correct F r) :
    r.score=0 ↔ ∃x,F.eval x=true := by
  obtain ⟨score,best⟩ := correct
  constructor
  · intro h
    exact ⟨view r.assignment,(EqualityChainCut.zero_violations ..).mp (by omega)⟩
  · rintro ⟨x,hx⟩
    have bound := best x
    rw [(EqualityChainCut.zero_violations ..).mpr hx] at bound
    omega

theorem score_cut (F : Formula n) (r : Optimum n) (correct : Correct F r) (zero : r.score=0) :
    IsingImprovement.weight F (EqualityChainCut.candidate F (view r.assignment))= -2 := by
  obtain ⟨score,_⟩ := correct
  rw [EqualityChainCut.candidate_weight,show EqualityChainCut.violations F (view r.assignment)=0 by omega]
  decide

end PhysicalPnp.ClauseCubicGauge
