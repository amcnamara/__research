import PhysicalPnp.ClauseRepairRaw
import PhysicalPnp.ParityGuardFixedWord

/-! Turn the particular witness returned by the raw clause search into a
state of the fixed two-strength board. The inverse model equivalence fills
the occurrence spins and fixed padding, and the last lift sets the guard true.
No state minimization appears in the state constructor. -/
namespace PhysicalPnp.ClauseRepairBoard

open ClauseRepairRaw (Method search load)
open SpectralRawSearch (Result)
open ClauseParityFixedInput (board spinCount clauses)
open ParityGuardFixedWord (State Site cutoff meter program)

theorem checked (method : Method) (w : Word) (r : Result) (hit : search method w=some r) :
    SpectralRawFormula.parse w=some r.input ∧ r.input.formula.eval r.assignment=true := by
  obtain ⟨p,parsed,loaded⟩ := Option.bind_eq_some_iff.mp hit
  cases small : ClauseLocalBlocks.fits p.formula <;> simp [load,small] at loaded
  cases made : method.tryBlocks (ClauseLocalBlocks.groups p.formula) with
  | none => simp [made] at loaded
  | some a =>
    cases ok : p.formula.eval a <;> simp [made,ok] at loaded
    subst r
    exact ⟨parsed,ok⟩

def fromChecked (w : Word) (r : Result)
    (certified : SpectralRawFormula.parse w=some r.input ∧ r.input.formula.eval r.assignment=true) : State w.length :=
  let physical := (ClauseParityFixedInput.models w r.input certified.1).symm ⟨r.assignment,certified.2⟩
  Fin.cons true physical.val

theorem fromChecked_attains (w : Word) (r : Result) (h) :
    meter w.length (program w) (fromChecked w r h)=cutoff w.length := by
  apply (ParityGuardFixedWord.at_cutoff w _).mpr
  let a := (ClauseParityFixedInput.models w r.input h.1).symm ⟨r.assignment,h.2⟩
  exact ⟨rfl,by simpa only [fromChecked,Fin.tail_cons] using a.property⟩

def state (method : Method) (w : Word) (r : Result) (hit : search method w=some r) : State w.length :=
  fromChecked w r (checked method w r hit)

/-- The raw entry point runs the deterministic search once and materializes
the complete board state on a successful return. -/
def repair (method : Method) (w : Word) : Option (Vector Bool (spinCount w.length+1)) :=
  match hit : search method w with
  | none => none
  | some r => some (Vector.ofFn (state method w r hit))

theorem repair_at (method : Method) (w : Word) (r : Result) (hit : search method w=some r) :
    repair method w=some (Vector.ofFn (state method w r hit)) := by
  unfold repair
  split
  · simp_all
  · rename_i r' h
    obtain rfl := Option.some.inj (h.symm.trans hit)
    rfl

theorem attained (method : Method) (w : Word) (r : Result) (hit : search method w=some r) :
    meter w.length (program w) (state method w r hit)=cutoff w.length :=
  fromChecked_attains w r (checked method w r hit)

/-- At an attaining board state, recover the assignment on the original
numeric labels, including the packed representation's default outside its
set of occurring names. -/
def original (w : Word) (p : SpectralRawFormula.Packed) (parse : SpectralRawFormula.parse w=some p)
    (v : State w.length) (energy : meter w.length (program w) v=cutoff w.length) : ℕ→Bool :=
  SpectralRawFormula.extend p (((ClauseParityFixedInput.models w p parse)
    ⟨Fin.tail v,((ParityGuardFixedWord.at_cutoff w v).mp energy).2⟩).val)

set_option maxHeartbeats 1600000 in
theorem original_identity (method : Method) (w : Word) (r : Result) (hit : search method w=some r) :
    original w r.input (checked method w r hit).1 (state method w r hit) (attained method w r hit)=r.raw := by
  let h := checked method w r hit
  let e := ClauseParityFixedInput.models w r.input h.1
  let a : ParsimoniousCNF.Models r.input.formula := ⟨r.assignment,h.2⟩
  let lifted := e.symm a
  have tail : Fin.tail (state method w r hit)=lifted.val := by
    exact Fin.tail_cons (α:=fun _ : Fin (spinCount w.length+1) => Bool) true lifted.val
  have same : (⟨Fin.tail (state method w r hit),
      ((ParityGuardFixedWord.at_cutoff w _).mp (attained method w r hit)).2⟩ : ParsimoniousCNF.Models (board w))=
      lifted := Subtype.ext tail
  exact congrArg (fun m : ParsimoniousCNF.Models r.input.formula => SpectralRawFormula.extend r.input m.val)
    ((congrArg e same).trans (e.apply_symm_apply a))

def reading (w : Word) (v : State w.length) : ℤ :=
  let installed := ParityGuardProgram.cache (board w)
  let bits := ParityGuardProgram.fromCache installed (clauses w.length)
  ParityGuardProgram.measure installed bits v

theorem reading_eq (w : Word) (v : State w.length) : reading w v=meter w.length (program w) v :=
  (ParityGuardProgram.measure_image (board w) (clauses w.length) v).trans
    (ParityGuardBinaryFormula.run_program _ _ _).symm

theorem vector_reading (method : Method) (w : Word) (v : Vector Bool (spinCount w.length+1))
    (found : repair method w=some v) : reading w v.get=cutoff w.length := by
  cases h : search method w with
  | none =>
    have empty : repair method w=none := by
      unfold repair
      split <;> simp_all
    simp [empty] at found
  | some r =>
    have eq := Option.some.inj ((repair_at method w r h).symm.trans found)
    subst v
    rw [reading_eq,show (Vector.ofFn (state method w r h)).get=state method w r h by
      funext i
      change (Vector.ofFn (state method w r h))[i.val]=_
      simp]
    exact attained method w r h

theorem hardware (w : Word) : (spinCount w.length+1)=2*(w.length+1)+1 ∧
    (ParityGuardProgram.image (board w) (clauses w.length)).toArray.size≤
      576*(w.length+1)*(2*w.length+3)^3+288*(w.length+1)+1 := by
  refine ⟨rfl,?_⟩
  rw [ParityGuardProgram.image_size,←ParityGuardBinaryFormula.site_count]
  exact ParityGuardFixedWord.mounting_size w.length

end PhysicalPnp.ClauseRepairBoard
