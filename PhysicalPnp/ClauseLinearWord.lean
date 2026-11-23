import PhysicalPnp.ClauseLinearCoverShape
import PhysicalPnp.ClauseLinearProbeRaw
import PhysicalPnp.ClausePairBlindWord
import PhysicalPnp.ClauseOverlapCube
import PhysicalPnp.ClauseOverlapLadderShape

/-! For every binary SAT input an equivalent linear proper ternary file
passes every one-site binary-subsystem test, including all no inputs.
An explicit matched 35-site control changes the satisfiability decision. -/

namespace PhysicalPnp.ClauseLinearWord

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClausePairBlindWord (sparse)
open ClauseOccurrenceCycle (Source ThreeSlots)
open ClauseLinearProbe (Linear Proper)
open ClausePairProbe (impossible scan refutes)

def slots (w : Word) : ThreeSlots (sparse w) := fun c hc=>((ClausePairBlindWord.shape w).2 c hc).2
def diagram (w : Word) := ClauseLinearCover.encode (sparse w) (slots w)
def file (w : Word) := HistoryCNF.serialize (diagram w)

theorem equivalent (w : Word) : HistoryCNF.BinarySAT (file w) ↔ HistoryCNF.BinarySAT w := by
  rw [file,HistoryCNF.serialize_sat_iff,diagram,ClauseLinearCover.encode_sat,←HistoryCNF.serialize_sat_iff]
  exact ClausePairBlindWord.equivalent w

theorem proper (w : Word) : Proper (diagram w) := ClauseLinearCover.encode_proper (sparse w) (slots w)
theorem linear (w : Word) : Linear (diagram w) :=
  ClauseLinearCover.encode_linear _ _ (fun c hc=>((ClausePairBlindWord.shape w).2 c hc).1)

theorem every_value (w : Word) (i) (b) : impossible (diagram w) i b=false :=
  ClauseLinearProbe.impossible_false _ (proper w) (linear w) i b

theorem all_clear (w : Word) : refutes (diagram w)=false := ClauseLinearProbe.refutes_false _ (proper w) (linear w)

theorem raw_report (w : Word) : ClauseLinearProbe.rawRefutes (file w)=some false :=
  ClauseLinearProbe.serialized_false _ (proper w) (linear w)

def inputClauses (L : ℕ) := 10*ClauseAffineBlindSource.tripleCount L+6
def sites (L : ℕ) := ClauseAffineBlindSource.variableCount L+6+4*inputClauses L
def clauses (L : ℕ) := 6*inputClauses L

theorem size (w : Word) : (diagram w).length=clauses w.length := by
  rw [diagram,ClauseLinearCover.encode,ClauseLinearCover.count,(ClausePairBlindWord.sizes w).1]
  exact Nat.mul_comm ..

private theorem records (F : Formula n) (h : Proper F) : LocalCNF.records F=4*F.length := by
  have same : F.map (fun c=>1+c.length)=F.map (fun _=>4) := List.map_congr_left fun c hc=>by rw [(h c hc).2]
  rw [LocalCNF.records,same,List.map_const',List.sum_replicate_nat,Nat.mul_comm]

theorem bit_length (w : Word) : (file w).length≤1+(2*sites w.length+3)*(4*clauses w.length) := by
  have bound := HistoryCNF.serialize_length (diagram w)
  rw [records _ (proper w),size] at bound
  apply bound.trans
  gcongr
  apply Nat.le_trans (Nat.size_le.mpr Nat.lt_two_pow_self)
  simp only [sites,inputClauses,(ClauseAffineBlindSource.sizes w).1,(ClausePairBlindWord.sizes w).1,Nat.mul_comm]
  rfl

def cubeSource (yes : Bool) : Source 3 8 := fun k i=>
  (i,!(ClauseOverlapCube.row (if yes && (k.val==2) then 3 else k.val) i))

def cube (yes : Bool) : Formula 35 := ClauseLinearCover.formula (cubeSource yes)
def cubeFile (yes : Bool) := HistoryCNF.serialize (cube yes)

theorem source_cube : ∀yes,ClauseOccurrenceCycle.original (cubeSource yes)=ClauseOverlapCube.formula yes := by
  decide +kernel

theorem cube_correct (yes : Bool) : HistoryCNF.BinarySAT (cubeFile yes) ↔ yes=true := by
  rw [cubeFile,HistoryCNF.serialize_sat_iff]
  constructor
  · rintro ⟨y,h⟩
    have projected := ClauseLinearCover.project_accepts (cubeSource yes) y h
    rw [source_cube] at projected
    exact ((ClauseOverlapCube.unique ..).mp projected).1
  · rintro rfl
    apply Exists.intro (ClauseLinearCover.lift (cubeSource true) (ClauseOverlapCube.row 2))
    apply (ClauseLinearCover.lift_accepts ..).mpr
    rw [source_cube]; exact (ClauseOverlapCube.unique ..).mpr ⟨rfl,rfl⟩

theorem cube_proper (yes : Bool) : Proper (cube yes) := ClauseLinearCover.formula_proper _
theorem cube_linear (yes : Bool) : Linear (cube yes) :=
  ClauseLinearCover.formula_linear _ (fun _=>Function.injective_id)

theorem cube_constants (yes b : Bool) : (cube yes).eval (fun _=>b)=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have projected := ClauseLinearCover.project_accepts (cubeSource yes) (fun _=>b) h
  rw [source_cube] at projected
  exact Bool.noConfusion ((ClauseOverlapCube.constants_fail yes b).symm.trans projected)

def geometry (yes : Bool) := ClauseOverlapLadder.shape (cube yes)
theorem cube_geometry : geometry true=geometry false := by decide +kernel
theorem cube_counts (yes : Bool) : (cube yes).length=48 := ClauseLinearCover.count _

open private encoded_shape from PhysicalPnp.ClauseOverlapLadderShape
theorem cube_bits : (cubeFile true).length=(cubeFile false).length := by
  rw [cubeFile,cubeFile,encoded_shape,encoded_shape]
  exact congrArg _ cube_geometry

theorem cube_scan (yes : Bool) (i : Fin 35) : (scan (cube yes)).get i=(false,false) := by
  simp [ClausePairProbe.scan_get,ClauseLinearProbe.impossible_false _ (cube_proper yes) (cube_linear yes)]

theorem matched : (geometry true,scan (cube true))=(geometry false,scan (cube false)) := by
  apply Prod.ext cube_geometry
  apply Vector.ext
  intro i hi
  exact (cube_scan true ⟨i,hi⟩).trans (cube_scan false ⟨i,hi⟩).symm

end PhysicalPnp.ClauseLinearWord
