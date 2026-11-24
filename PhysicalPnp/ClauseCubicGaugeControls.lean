import PhysicalPnp.ClauseCubicGaugeOptimizer

/-! A mixed-sign seven-row file needs a coordinate change and has a unique
recoverable witness. The satisfiable three-site parity file fails every
frame, even though its entire energy is already known exactly. -/

namespace PhysicalPnp.ClauseCubicGauge.Controls

open LocalReferenceSpin (Formula)
open ClauseThermalPinTomography (WidthAtMost)
open ClauseThermalPinReconstruction.ArrayDecoder (sample)

def target : Bits 3 := fun i=>decide (i≠1)

def mixed : Formula 3 :=
  [false,true].flatMap fun a=>[false,true].flatMap fun b=>[false,true].flatMap fun c=>
    if a && !b && c then [] else [[(0,!a),(1,!b),(2,!c)]]

theorem mixed_shape : mixed.length=7 ∧ widthCheck mixed=true := by decide

theorem mixed_eval (x : Bits 3) : mixed.eval x=true ↔ x=target := by decide +revert

/-- The raw, unswitched orientation violates one visible face test. -/
theorem mixed_wrong_frame :
    curvature (fun x=>(EqualityChainCut.violations mixed x:ℤ)) (0:Fin 3) 1 (fun _=>true)=1 := by decide

theorem mixed_gauge : (formulaGauge mixed).isSome=true := by decide +kernel

theorem mixed_recovery (read : Support 3→ℚ) (close : Close mixed read) :
    ∃ r, optimizeBank (sample read)=some r ∧ view r.assignment=target ∧ r.score=0 := by
  have width := (widthCheck_eq mixed).mp mixed_shape.2
  have legal := (formulaGauge_complete mixed width).mp (Option.isSome_iff_exists.mp mixed_gauge)
  obtain ⟨r,hit⟩ := (optimizeBank_returns mixed width read close).mpr legal
  have correct := optimizeBank_correct mixed width read close r hit
  have zero := (score_zero mixed r correct).mpr ⟨target,(mixed_eval target).mpr rfl⟩
  have count := correct.1
  exact ⟨r,hit,(mixed_eval _).mp ((EqualityChainCut.zero_violations ..).mp (by omega)),zero⟩

/-- The extra negative unit disagrees with the unique three-site witness. -/
def conflicting : Formula 3 := [(0,false)]::mixed

theorem conflicting_score (read : Support 3→ℚ) (close : Close conflicting read) :
    ∃ r, optimizeBank (sample read)=some r ∧ r.score=8 := by
  have width := (widthCheck_eq conflicting).mp (by decide)
  have gauge : (formulaGauge conflicting).isSome=true := by decide +kernel
  have legal := (formulaGauge_complete conflicting width).mp (Option.isSome_iff_exists.mp gauge)
  obtain ⟨r,hit⟩ := (optimizeBank_returns conflicting width read close).mpr legal
  obtain ⟨score,best⟩ := optimizeBank_correct conflicting width read close r hit
  have upper := best target
  rw [show EqualityChainCut.violations conflicting target=1 by decide] at upper
  have lower (x : Bits 3) : 0<EqualityChainCut.violations conflicting x := by decide +revert
  have := lower (view r.assignment)
  exact ⟨r,hit,by omega⟩

theorem parity_refused (b : Bool) : optimize (ClauseWalsh.xorThree b)=none := by
  cases b <;> decide +kernel

theorem parity_satisfiable (b : Bool) : ∃x,(ClauseWalsh.xorThree b).eval x=true := by
  refine ⟨fun i=>if i=0 then b else false,?_⟩
  cases b <;> decide

/-- All three pairs of a single positive OR permit opposite orientations; the
three simultaneous pair requirements contradict each other. -/
def positiveOr : Formula 3 := [[(0,true),(1,true),(2,true)]]

theorem opposite_pairs (i j : Fin 3) (ne : i≠j) :
    ceiling (ClauseWalshTemplate.records positiveOr) i j false true=0 ∧
      ceiling (ClauseWalshTemplate.records positiveOr) i j false false=2 := by decide +revert

theorem triangle_refused : optimize positiveOr=none ∧ positiveOr.eval (fun _=>true)=true := by decide +kernel

theorem parity_bank_refused (b : Bool) (read : Support 3→ℚ) (close : Close (ClauseWalsh.xorThree b) read) :
    optimizeBank (sample read)=none := by
  have width : WidthAtMost (ClauseWalsh.xorThree b) 3 := (widthCheck_eq _).mp (by cases b <;> decide)
  cases eq : optimizeBank (sample read) with
  | none=>rfl
  | some r=>
    have g := (optimizeBank_returns _ width read close).mp ⟨r,eq⟩
    obtain ⟨q,h⟩ := (optimize_returns _).mpr ⟨width,g⟩
    rw [parity_refused] at h
    contradiction

end PhysicalPnp.ClauseCubicGauge.Controls
