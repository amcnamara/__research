import PhysicalPnp.GridWitnessOrderFiles
import PhysicalPnp.ClauseSparseEliminateStall
import PhysicalPnp.ClausePairBlindRestriction

/-! Each grid edge receives its positive and negative NAE clauses with one
common phase. The sites equal to the phase form an independent set. -/
namespace PhysicalPnp.AnchoredPhaseGrid

open Std.Sat (CNF)
open GridWitnessOrder (Site Adj Independent number edges)

abbrev Var (m : ℕ) := Fin (m*m+1)
def phase (m : ℕ) : Var m := 0
def site (p : Site m) : Var m := (number m p).succ

def row (e : Site m × Site m) (b : Bool) : CNF.Clause (Var m) :=
  [(phase m,b),(site e.1,b),(site e.2,b)]

def blocks (es : List (Site m × Site m)) : CNF (Var m) := es.flatMap (fun e=>[row e true,row e false])
def formula (m : ℕ) := blocks (edges m)
def file (m : ℕ) := HistoryCNF.serialize (formula m)

def assignment (b : Bool) (a : Site m → Bool) : Var m → Bool := Fin.cons b (a ∘ (number m).symm)

@[simp] theorem at_phase (b : Bool) (a : Site m → Bool) : assignment b a (phase m)=b := rfl
@[simp] theorem at_site (b : Bool) (a : Site m → Bool) (p : Site m) : assignment b a (site p)=a p := by
  simp [assignment,site]

theorem row_mem (e : Site m × Site m) (es : List (Site m × Site m)) (he : e∈es) (b : Bool) : row e b∈blocks es := by
  apply List.mem_flatMap.mpr;exact ⟨e,he,by cases b <;> simp⟩

theorem proper (m : ℕ) : ClauseLinearProbe.Proper (formula m) := by
  intro c hc
  obtain ⟨e,he,hit⟩ := List.mem_flatMap.mp hc
  have ne : e.1≠e.2 := by
    have adj := (GridWitnessOrder.adjacent_iff ..).mpr (Or.inl he)
    intro eq;rw [eq] at adj;exact GridWitnessOrder.adj_irrefl _ adj
  have distinct (i : Fin (m*m)) : (0 : Var m) ≠ i.succ := (Fin.succ_ne_zero i).symm
  rcases List.mem_cons.mp hit with rfl | last
  · simp [ClauseLinearProbe.names,row,phase,site,ne,distinct]
  · obtain rfl:=List.mem_singleton.mp last; simp [ClauseLinearProbe.names,row,phase,site,ne,distinct]

private theorem edge_test (e : Site m × Site m) (x : Var m → Bool) :
    ((row e true).eval x=true ∧ (row e false).eval x=true) ↔
      ¬((x (site e.1)==x (phase m))=true ∧ (x (site e.2)==x (phase m))=true) := by
  cases ph:x (phase m) <;> cases a:x (site e.1) <;> cases b:x (site e.2) <;>
    simp [row,CNF.Clause.eval,ph,a,b]

theorem eval_iff (m : ℕ) (x : Var m → Bool) :
    (formula m).eval x=true ↔ Independent (fun p=>x (site p)==x (phase m)) := by
  have test : (formula m).eval x=true ↔ ∀ e∈edges m,
      (row e true).eval x=true ∧ (row e false).eval x=true := by
    simp [formula,blocks,CNF.eval,List.all_flatMap,List.all_eq_true]
  rw [test]; constructor
  · intro good p q h;rcases (GridWitnessOrder.adjacent_iff p q).mp h with edge | edge
    · exact (edge_test (p,q) x).mp (good _ edge)
    · exact fun both=>(edge_test (q,p) x).mp (good _ edge) both.symm
  · intro ind e he;exact (edge_test e x).mpr (ind e.1 e.2 ((GridWitnessOrder.adjacent_iff ..).mpr (.inl he)))

theorem section_true (a : Site m → Bool) : (formula m).eval (assignment true a)=true ↔ Independent a := by
  simpa using eval_iff m (assignment true a)

theorem section_false (a : Site m → Bool) :
    (formula m).eval (assignment false a)=true ↔ Independent (fun p=>!a p) := by
  simpa using eval_iff m (assignment false a)

/-- The original binary encoding with arbitrary numeric input valuation. -/
theorem raw_mask (m : ℕ) (a : ℕ → Bool) :
    BinarySATVerifier.accepts (file m) (VerifierMaskRigidity.fullMask (file m) a)=true ↔
      Independent (fun p : Site m=>a (site p).val==a 0) := by
  rw [GridWitnessOrder.fullMask_iff (file m) _ (HistoryCNF.parse_serialize _),CNF.eval_relabel,eval_iff]
  rfl

theorem witness (m : ℕ) : BinarySATVerifier.accepts (file m)
    (VerifierMaskRigidity.fullMask (file m) (fun i=>decide (i=0)))=true := by
  rw [raw_mask];simp [site]

theorem file_yes (m : ℕ) : HistoryCNF.BinarySAT (file m) :=
  (HistoryCNF.serialize_sat_iff (formula m)).mpr ⟨_,(section_true _).mpr (GridWitnessOrder.independent_zero m)⟩

theorem clauses (m : ℕ) : (formula m).length=4*m*(m-1) := by
  simp [formula,blocks,List.length_flatMap,List.sum_replicate,GridWitnessOrder.edge_count];ring

theorem records (m : ℕ) : LocalCNF.records (formula m)=16*m*(m-1) := by
  have fees : (formula m).map (fun c=>1+c.length)=(formula m).map (fun _=>4) := by
    apply List.map_congr_left;intro c mem;rw [(proper m c mem).2]
  simp [LocalCNF.records,fees,clauses,List.sum_replicate];ring

theorem file_length (m : ℕ) : (file m).length ≤ 1+(2*(m*m+1).size+3)*(16*m*(m-1)) := by
  simpa only [file,records] using HistoryCNF.serialize_length (formula m)

/-- Literal lists left after fixing the public phase. -/
def pairs (es : List (Site m × Site m)) (b : Bool) : CNF (Var m) :=
  es.map (fun e=>[(site e.1,b),(site e.2,b)])

private theorem restrict_blocks (es : List (Site m × Site m)) (b : Bool) :
    ClausePairBlindRestriction.restrict (blocks es) (phase m) b = pairs es (!b) := by
  induction es with
  | nil=>rfl
  | cons e es ih=>
    cases b <;> simp [blocks,List.filterMap_append,ClausePairBlindRestriction.restrict,ClausePairBlindRestriction.row,
      row,site,phase,pairs] at ih ⊢ <;> exact ih

theorem phase_true_residual (m : ℕ) : ClausePairBlindRestriction.restrict (formula m) (phase m) true =
    (GridWitnessOrder.formula m).relabel Fin.succ := by
  rw [formula,restrict_blocks];simp [pairs,GridWitnessOrder.formula,GridWitnessOrder.row,CNF.relabel,
    CNF.Clause.relabel,site,List.map_map,Function.comp_def]

theorem phase_false_residual (m : ℕ) : ClausePairBlindRestriction.restrict (formula m) (phase m) false =
    pairs (edges m) true := restrict_blocks _ false

end PhysicalPnp.AnchoredPhaseGrid
