import PhysicalPnp.GroundReadoutFlowIsing
import PhysicalPnp.GroundReadoutFlowTernary
import PhysicalPnp.GroundReadoutBinarySolver

/-! Find a concrete optimal cut or attractive-network ground assignment that
meets every binary observation, or certify that no such assignment exists. -/
namespace PhysicalPnp.GroundReadoutFlow

open SignedCutFlow (Digraph Side Signed source sink free extend)
open GroundReadoutBinary (holds)

def values (v : Vector Bool n) (i : Fin n) := v[i.val]

def findCut (G : Digraph n m) (s t : Fin n) (goals : List (Readout n)) :=
  GroundReadoutBinarySolver.solve (program G s t goals)

theorem findCut_sound (G : Digraph n m) (s t : Fin n) (ne : s≠t) (goals : List (Readout n))
    (v : Vector Bool n) (hit : findCut G s t goals=some v) :
    Minimum G s t (values v) ∧ Observed goals (values v) :=
  (program_spec G s t ne goals _).mp (GroundReadoutBinarySolver.sound _ v hit)

theorem findCut_complete (G : Digraph n m) (s t : Fin n) (ne : s≠t) (goals : List (Readout n)) :
    (∃v,findCut G s t goals=some v) ↔ ∃x,Minimum G s t x ∧ Observed goals x := by
  rw [findCut,GroundReadoutBinarySolver.complete]
  exact exists_congr (program_spec G s t ne goals)

private def project (v : Vector Bool (n+2)) := Vector.ofFn (fun i : Fin n=>values v (free i))

private theorem project_values (v : Vector Bool (n+2)) : values (project v)=restrict (values v) := by
  funext i
  simp [values,project,restrict]

/-- The result contains only the original spin labels; the two terminals are internal. -/
def findGround (G : Signed n m) (unary : Unary n k) (goals : List (Readout n)) :=
  (GroundReadoutBinarySolver.solve (isingProgram G unary goals)).map project

theorem findGround_sound (G : Signed n m) (attractive : ∀e,G.negative e=false) (unary : Unary n k)
    (goals : List (Readout n)) (v : Vector Bool n) (hit : findGround G unary goals=some v) :
    Ground G unary (values v) ∧ Observed goals (values v) := by
  cases sol : GroundReadoutBinarySolver.solve (isingProgram G unary goals) with
  | none => simp [findGround,sol] at hit
  | some y =>
    dsimp only [findGround] at hit
    rw [sol] at hit
    replace hit := Option.some.inj (show some (project y)=some v from hit)
    subst v
    rw [project_values]
    exact ((ising_spec G attractive unary goals _).mp (GroundReadoutBinarySolver.sound _ y sol)).2.2

theorem findGround_complete (G : Signed n m) (attractive : ∀e,G.negative e=false) (unary : Unary n k)
    (goals : List (Readout n)) :
    (∃v,findGround G unary goals=some v) ↔ ∃x,Ground G unary x ∧ Observed goals x := by
  constructor
  · rintro ⟨v,hit⟩
    exact ⟨values v,findGround_sound G attractive unary goals v hit⟩
  · rintro ⟨x,ground,obs⟩
    have fit := (ising_spec G attractive unary goals (extend x)).mpr
      ⟨SignedCutFlow.extend_source x,SignedCutFlow.extend_sink x,by rw [restrict_extend]; exact ground,
        by rw [restrict_extend]; exact obs⟩
    obtain ⟨y,hit⟩ := (GroundReadoutBinarySolver.complete _).mpr ⟨extend x,fit⟩
    exact ⟨project y,by simp [findGround,hit]⟩

theorem findGround_none (G : Signed n m) (attractive : ∀e,G.negative e=false) (unary : Unary n k)
    (goals : List (Readout n)) :
    findGround G unary goals=none ↔ ¬∃x,Ground G unary x ∧ Observed goals x := by
  rw [←findGround_complete G attractive unary goals]
  cases findGround G unary goals <;> simp

end PhysicalPnp.GroundReadoutFlow
