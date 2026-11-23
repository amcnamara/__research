import PhysicalPnp.IsingImprovement
import PhysicalPnp.SignedCutQuotient

/-! Physical boundary readout and partial assignment tests on one fixed
two-track verifier. A single gauge patch serves all formula variables. -/
namespace PhysicalPnp.IsingPinnedFeasibility

open LocalReferenceSpin (Formula)
open IsingTwoTrackVerifier (State order source energy)
open IsingImprovement (reference modelState modelOfImprovement decodeGauge)
open IsingPatchLayout (Side Spin)

/-- The first two ports are the shared gauge and the activity selector. -/
abbrev Port (d : ℕ) := Bool ⊕ Fin d
def gauge : Port d := .inl false
def selector : Port d := .inl true
def variablePort (i : Fin d) : Port d := .inr i

def vertex (F : Formula d) : Port d→IsingGaugeGrid.Vertex F
  | .inl false => .inr (IsingGaugeGrid.origin F)
  | .inl true => .inl (IsingGrid.readBit F)
  | .inr i => .inl (.horizontal (PlanarVerifierReadout.spinIndex F (LocalReferenceSpin.wire F i 0)) 0)

def patchId (F : Formula d) (p : Port d) : Fin (order F) :=
  IsingListPatch.original (IsingSelectorRecords.m F) (IsingSelectorRecords.vertex F (vertex F p))

def address (F : Formula d) (p : Port d) (r : Side (order F)) : Spin (order F) := .inl (patchId F p,r,0)

theorem coordinates (F : Formula d) (p : Port d) (r : Side (order F)) :
    IsingPatchLayout.position (address F p r)=(r.val+(4*order F+1)*(patchId F p).val,4*order F) ∧
    IsingPatchLayout.track (address F p r)=false := by
  change (r.val+(IsingPatchNetwork.width (order F)+1)*(patchId F p).val,IsingPatchNetwork.width (order F)-0)=_ ∧ _
  simp [IsingPatchNetwork.width,Nat.mul_comm,IsingPatchLayout.track,address]

def vote (F : Formula d) (x : State F) (p : Port d) := decodeGauge F x (vertex F p)

private theorem source_count (S : IsingListPatch.Source n m) (x : SignedCutQuotient.State n m) (i : Fin n) :
    IsingListPatch.rounded S x i=SignedCutQuotient.decodeBoundary n m (SignedCutQuotient.readBoundary n m x) i := by
  let flat := fun _ : Fin n => false
  have eq := (SignedCutQuotient.decode_boundary S flat x).trans (SignedCutQuotient.project_eq_rounded S flat x)
  exact congrFun eq.symm i

theorem vote_count (F : Formula d) (x : State F) (p : Port d) : vote F x p=decide (2*order F+1≤
    (Finset.univ.filter (fun r => x (address F p r)=true)).card) := by
  have count := @source_count (IsingSelectorRecords.n F) (IsingSelectorRecords.m F) (source F) x (IsingSelectorRecords.vertex F (vertex F p))
  simpa only [vote,decodeGauge,Function.comp_apply,address,patchId,SignedCutQuotient.decodeBoundary,SignedCutQuotient.readBoundary] using count

def relative (F : Formula d) (x : State F) (p : Port d) := IsingGaugeGrid.flipBit (vote F x gauge) (vote F x p)
def read (F : Formula d) (x : State F) (i : Fin d) := relative F x (variablePort i)
def Improves (F : Formula d) (x : State F) := energy F x<energy F (reference F)

private theorem sector_bit (F : Formula d) (pin : Bool)
    (g : IsingGaugeGrid.GroundAt F (IsingGaugeGrid.referenceSite F) pin true) (i : Fin d) :
    (LocalReferenceSpin.activeEquiv F (IsingImprovement.sector F pin true g)).val i=
      IsingGaugeGrid.relative F g.val (.horizontal (PlanarVerifierReadout.spinIndex F (LocalReferenceSpin.wire F i 0)) 0) := rfl

private theorem lowest_state (F : Formula d)
    (z : {s : IsingGaugeGrid.State F // IsingGaugeDecision.energy F s=IsingGrid.offset F}) :
    ((IsingGaugeDecision.lowestEquiv F z).2).val=z.val := rfl

theorem read_model (F : Formula d) (x : State F) (h : Improves F x) :
    read F x=(modelOfImprovement F x h).val := by
  funext i
  unfold modelOfImprovement
  rw [sector_bit,lowest_state]
  simp only [read,relative,vote,gauge,variablePort,vertex,IsingGaugeGrid.relative,IsingGaugeGrid.decoded,IsingGaugeGrid.gauge,IsingGaugeGrid.data]

private theorem selected (F : Formula d) (z : IsingGaugeGrid.State F) (h : IsingGaugeDecision.energy F z=IsingGrid.offset F) :
    IsingGaugeGrid.relative F z (IsingGrid.readBit F)=true := by
  obtain ⟨zero,on⟩ := (IsingGaugeDecision.at_floor F z).mp h
  have same := ((IsingGaugeGrid.at_offset_iff F z).mp zero).1 (IsingGaugeGrid.referenceSite F)
  unfold IsingGaugeGrid.readAt IsingGaugeGrid.decoded at on
  rw [same] at on
  exact on

theorem active (F : Formula d) (x : State F) (h : Improves F x) : relative F x selector=true := by
  have on := selected F (decodeGauge F x) (IsingImprovement.decoder_floor F x h)
  simpa only [relative,vote,gauge,selector,vertex,IsingGaugeGrid.relative,IsingGaugeGrid.decoded,IsingGaugeGrid.gauge,IsingGaugeGrid.data] using on

theorem read_lift (F : Formula d) (a : ParsimoniousCNF.Models F) : read F (modelState F a)=a.val := by
  rw [read_model F _ (IsingImprovement.model_better F a),IsingImprovement.model_roundtrip]

def Matches (p : Fin d→Option Bool) (a : Fin d→Bool) := ∀ i b,p i=some b → a i=b

def Feasible (F : Formula d) (p : Fin d→Option Bool) :=
  ∃ x : State F,Improves F x ∧ relative F x selector=true ∧ Matches p (read F x)

theorem feasible_iff (F : Formula d) (p : Fin d→Option Bool) :
    Feasible F p ↔ ∃ a : ParsimoniousCNF.Models F,Matches p a.val := by
  constructor
  · rintro ⟨x,h,_,pins⟩
    exact ⟨modelOfImprovement F x h,read_model F x h ▸ pins⟩
  · rintro ⟨a,pins⟩
    have h := IsingImprovement.model_better F a
    exact ⟨modelState F a,h,active F _ h,by simpa only [read_lift] using pins⟩

instance (F : Formula d) (p : Fin d→Option Bool) : Decidable (Feasible F p) := by
  letI dec (x : State F) : Decidable (Matches p (read F x)) := by
    unfold Matches
    infer_instance
  letI better (x : State F) : Decidable (Improves F x) := inferInstanceAs (Decidable (energy F x<energy F (reference F)))
  exact Fintype.decidableExistsFintype

def query (F : Formula d) (p : Fin d→Option Bool) : Bool := decide (Feasible F p)

theorem query_iff (F : Formula d) (p : Fin d→Option Bool) :
    query F p=true ↔ ∃ a : ParsimoniousCNF.Models F, Matches p a.val := by
  exact decide_eq_true_iff.trans (feasible_iff F p)

end PhysicalPnp.IsingPinnedFeasibility
