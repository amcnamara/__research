import PhysicalPnp.VerifierMaskParityLayout
import PhysicalPnp.VerifierMaskParityAffine
import PhysicalPnp.VerifierMaskRigidity

/-! For one unsigned spelling, Gaussian elimination on its occurrence
matrix programs a single raw-input finite machine. All literal polarities
can vary together. The machine writes the physical witness mask itself.
The unsigned program is a separately supplied compilation resource. -/
namespace PhysicalPnp.VerifierMaskParityTemplate

open Std.Sat
open VerifierMaskParityLayout
open VerifierMaskParityAffine
open VerifierMaskParityRepair (OddRows)
open scoped symmDiff
open private relabel_odd from PhysicalPnp.VerifierMaskParityRepair
open private build_recover from PhysicalPnp.ParityBasis

private def support (S : Shape) : List (Occ S)→Finset (Fin (keys S).length)
  | []=>∅
  | o::os=>{site S o} ∆ support S os

private def right (S : Shape) : List (Occ S)→Form (tags S).length
  | []=>constant true
  | o::os=>plus (plus (constant true) (coordinate (port S o))) (right S os)

private def bits (S : Shape) (s : Occ S→Bool) (j : Fin (tags S).length) :=
  VerifierMaskParityWriter.bitAt (word S s) j

private theorem equation_row (S : Shape) (s : Occ S→Bool) (os : List (Occ S)) :
    VerifierMaskParityRepair.equation (os.map (fun o=>(site S o,s o)))=
      (support S os,eval (right S os) (bits S s)) := by
  induction os with
  | nil=>simp [VerifierMaskParityRepair.equation,support,right]
  | cons o os ih=>
    simp [VerifierMaskParityRepair.equation,support,right,ih,bits,read_port]

def rows (S : Shape) (j : Fin S.length) := support S (rowOcc S j)
def targets (S : Shape) := Vector.ofFn (fun j : Fin S.length=>right S (rowOcc S j))
def plan (S : Shape) := ParityBasis.build S.length (rows S)
def solved (S : Shape) := back (plan S) (targets S)

private theorem equations (S : Shape) (s : Occ S→Bool) (a : Fin (keys S).length→Bool) :
    OddRows (typed S s) a ↔
      ParityBasis.rowWord (rows S) a=(fun j=>eval ((targets S).get j) (bits S s)) := by
  rw [←VerifierMaskParityRepair.compiled_iff,funext_iff]
  simp [typed,ClauseLocalAffine.Satisfies,ClauseLocalAffine.holds,List.map_map,Function.comp_def,
    equation_row,ParityBasis.rowWord,rows,targets,Vector.get]

theorem solution (S : Shape) (s : Occ S→Bool) (possible : ∃a,OddRows (typed S s) a) :
    (typed S s).eval (fun i=>eval ((solved S).get i) (bits S s))=true := by
  obtain ⟨a,ha⟩:=possible
  let b:=fun j=>eval ((targets S).get j) (bits S s)
  have ok := (ParityBasis.build_consistent_iff (rows S) b).mpr ⟨a,(equations S s a).mp ha⟩
  apply VerifierMaskParityRepair.odd_sat
  apply (equations S s _).mpr
  rw [solved,back_eval]
  exact build_recover _ _ _ ok

/-- The map writes false on all framing bits. At a sign port it computes
the equality of the recovered variable and that public sign. -/
def outputs (S : Shape) (j : Fin (tags S).length) : Form (tags S).length :=
  match (tags S).get j with
  | .fixed _=>constant false
  | .hole o=>plus (constant true) (plus ((solved S).get (site S o)) (coordinate (port S o)))

def emit (S : Shape) : Word→Word :=
  VerifierMaskParityWriter.value (matrix (outputs S)) (offsets (outputs S))

private theorem xor_eq (a b : Bool) : (true ^^ (a ^^ b))=(a == b) := by
  cases a <;> cases b <;> rfl

theorem emit_eq (S : Shape) (s : Occ S→Bool) :
    emit S (word S s)=mask S (fun o=>eval ((solved S).get (site S o)) (bits S s) == s o) := by
  rw [emit,writer_value]
  apply List.ext_getElem
  · simp [mask]
  · intro j hj hj'
    have h : j<(tags S).length := by simpa [mask] using hj'
    simp only [List.getElem_ofFn,mask,List.getElem_map]
    cases tag : (tags S)[j] with
    | fixed b=>simp [outputs,List.get_eq_getElem,tag,flag]
    | hole o=>
      simp only [outputs,List.get_eq_getElem,tag,flag,plus_eval,constant_eval,coordinate_eval,read_port]
      exact xor_eq _ _

theorem on_odd (S : Shape) (s : Occ S→Bool) (possible : ∃a,OddRows (typed S s) a) :
    BinarySATVerifier.accepts (word S s) (emit S (word S s))=true := by
  rw [emit_eq]
  exact accepts S s _ (solution S s possible)

theorem on_singleton (S : Shape) (s : Occ S→Bool)
    (single : Nat.card (VerifierProjectionLine.Fiber (word S s) true)=1) :
    BinarySATVerifier.accepts (word S s) (emit S (word S s))=true := by
  have parsed : HistoryCNF.parse (word S s)=some (BinarySATRaw.meaning (filled S s)) :=
    (congrArg HistoryCNF.parse (word_eq S s)).trans (BinarySATRaw.parse_code _)
  obtain ⟨⟨a,sat⟩,one,_⟩:=VerifierMaskRigidity.singleton _ _ parsed single
  apply on_odd
  refine ⟨a ∘ (keys S).get,(relabel_odd _ _ _).mp ?_⟩
  rw [meaning]
  intro c hc
  rw [one a sat c hc]
  decide

theorem writes (S : Shape) : MachineReduction.Writes (emit S) :=
  VerifierMaskParityWriter.writes _ _

noncomputable def machine (S : Shape) :=
  HistoryWriter.Stream.compiler (VerifierMaskParityWriter.graph (matrix (outputs S)) (offsets (outputs S)))
    (VerifierMaskParityWriter.first (tags S).length (offsets (outputs S)) 0)

noncomputable def display (S : Shape) : Symbol (machine S).workSymbols→Mark :=
  HistoryWriter.Stream.display (VerifierMaskParityWriter.graph (matrix (outputs S)) (offsets (outputs S)))
    (VerifierMaskParityWriter.first (tags S).length (offsets (outputs S)) 0)

def budget (L : ℕ) := 1+(L*(L+2)+1)*(2*(L*(L+2))+2)

/-- One finite-control one-head machine and one display for every polarity
setting of this unsigned file. The clock includes the final output delimiter
and the head's return to zero. -/
theorem native (S : Shape) (s : Occ S→Bool) :
    let x:=word S s
    ∃t≤budget x.length,let c:=(machine S).run ((machine S).initial x []) t
      c.control=.halt true ∧ MachineReduction.Fresh (machine S) (display S) (emit S x) c := by
  simpa only [budget,word,List.length_map] using
    VerifierMaskParityWriter.native (matrix (outputs S)) (offsets (outputs S)) (word S s)

/-- The initial native state is in addition to these extra control labels.
The 64 work symbols are added to the four source input marks. -/
theorem machine_size (S : Shape) :
    let L:=(tags S).length
    (machine S).extraStates=3*(2*L*(L+1)+2*L)+5 ∧ (machine S).workSymbols=64 := by
  let L:=(tags S).length
  let Q:=VerifierMaskParityWriter.Phase L L
  let mode : HistoryWriter.Stream.Tape.Mode Q Unit ≃
      (Unit ⊕ (Option Q ⊕ (Option (Option Q) ⊕ Option Q))) :=
    ⟨fun | .boot=>.inl () | .seek q=>.inr (.inl q) | .home c=>.inr (.inr (.inl c))
         | .erase _ q=>.inr (.inr (.inr q)),
     fun | .inl _=>.boot | .inr (.inl q)=>.seek q | .inr (.inr (.inl c))=>.home c
         | .inr (.inr (.inr q))=>.erase () q,
     fun x=>by cases x <;> rfl,
     fun x=>by rcases x with ⟨⟩ | (_ | (_ | _)) <;> rfl⟩
  constructor
  · change Fintype.card (HistoryWriter.Stream.Tape.Mode Q Unit)=_
    rw [Fintype.card_congr mode]
    simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_option,Q,VerifierMaskParityWriter.phase_count]
    dsimp [L]
    ring
  · change Fintype.card (HistoryWriter.Stream.Tape.Cell Unit)=64
    decide

/-- The same finite tape run both writes the fresh stream and supplies an
accepting witness to the original raw verifier on the singleton promise. -/
theorem native_singleton (S : Shape) (s : Occ S→Bool)
    (single : Nat.card (VerifierProjectionLine.Fiber (word S s) true)=1) :
    let x:=word S s
    ∃u≤budget x.length, ∃w,
      let c:=(machine S).run ((machine S).initial x []) u
      c.control=.halt true ∧ MachineReduction.Fresh (machine S) (display S) w c ∧
        BinarySATVerifier.accepts x w=true := by
  obtain ⟨u,clock,flag,fresh⟩:=native S s
  exact ⟨u,clock,_,flag,fresh,on_singleton S s single⟩

end PhysicalPnp.VerifierMaskParityTemplate
