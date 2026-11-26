import PhysicalPnp.SingleRailPCGraph

/-! The compact physical equation system has one Boolean variable per ring
station and one linear equation per junction. Only the sum equations and
Booleanity are needed for this transfer, even without the expanded CNF. -/
namespace PhysicalPnp.SingleRailPC

open SharingCircle (Order rot)
open IncidenceBag.Color (Edges)
open TernaryGridPC MvPolynomial
open TernaryGridPC.Files (ClauseAxiom falseProduct)
open Std.Sat (CNF)

inductive StationAxiom (e p : Order m) : Poly (Fin m) → Prop
  | bit (i : Fin m) : StationAxiom e p (X i^2-X i)
  | row (i : Fin m) : StationAxiom e p (X i+X (e i)+X (p i)-1)

private def level (b : Bool) : Scalar := if b then 1 else 0

theorem station_boolean (e p : Order m) (a : Fin m→Bool) :
    (∀f,StationAxiom e p f → eval (level ∘ a) f=0) ↔ SharingCircle.Reduced e p a := by
  have row : ∀ u v t : Bool, level u+level v+level t-1=0 ↔
      u.toNat+v.toNat+t.toNat=1 := by decide +kernel
  have boolean : ∀u : Bool, (level u)^2-level u=0 := by decide +kernel
  constructor
  · exact fun ok i => (row ..).mp (by simpa using ok _ (.row i))
  · intro ok f given
    cases given with
    | bit i => simpa using boolean (a i)
    | row i => simpa using (row ..).mpr (ok i)

theorem station_models (e p : Order m) :
    (∃ x,∀f,StationAxiom e p f → eval x f=0) ↔ ∃a,SharingCircle.Reduced e p a := by
  have digits : ∀u:Scalar, u^2-u=0 → level (decide (u=1))=u := by decide +kernel
  constructor
  · rintro ⟨x,ok⟩
    let a i:=decide (x i=1)
    have eq_ : level ∘ a=x := funext fun i => digits (x i) (by simpa using ok _ (.bit i))
    exact ⟨a,(station_boolean e p a).mp (eq_ ▸ ok)⟩
  · rintro ⟨a,ok⟩
    exact ⟨_,(station_boolean e p a).mpr ok⟩

theorem station_compiler (w : Word) (G : CNF ℕ) (read : HistoryCNF.parse w=some G) (good : []∉G)
    (small : ∀c∈G,c.length≤3) {d}
    (proof : Refutes (StationAxiom (rot _) (SingleRailSAT.program w)) d) :
    Refutes (ClauseAxiom G) (max 6 (3*d)) := by
  have eq_:=original_eq w G read good
  have width : ∀i,(stationWire w i).width≤3 := station_width w (eq_ ▸ small)
  have bits (i : ℕ) : Derives (ClauseAxiom G) 6 (X i^2-X i) :=
    .initial (.boolean _) ((totalDegree_sub ..).trans (by simp))
  have zero : Derives (ClauseAxiom G) 6 0 := by simpa using (bits 0).scale 0
  have inputs (p) (h : StationAxiom (rot _) (SingleRailSAT.program w) p) :
      Derives (ClauseAxiom G) 6 (aeval (fun j=>(stationWire w j).val) p) := by
    cases h with
    | bit i => simpa using (stationWire w i).boolean zero bits (by have := width i; omega)
    | row i =>
      have h := station_rows w i
      rw [eq_] at h
      change Allowed G ((stationWire w i).val+(stationWire w (rot _ i)).val+
        (stationWire w (SingleRailSAT.program w i)).val-1) at h
      simp only [map_add,map_sub,aeval_X,map_one]
      rcases h with null|⟨c,here,eqc⟩
      · exact (congrArg (Derives (ClauseAxiom G) 6) null).mpr zero
      · have fit := (false_degree c).trans ((small c here).trans (by decide : 3≤6))
        apply (congrArg (Derives (ClauseAxiom G) 6) eqc).mpr
        simpa using zero.sub (.initial (.clause here) fit)
  simpa using simulate (stationWire w) 3 6 width inputs proof

theorem station_refutation (h : 0<n) (es : Edges n) {d}
    (proof : Refutes (StationAxiom (rot _) (SingleRailSAT.program (Files.word es))) d) :
    Refutes (IndicatorAxiom es) (max 6 (3*d)) := by
  have first := station_compiler _ (sourceGraph es) (Files.parsed_address es)
    (source_nonempty es) (fun c hc=>(shape es c hc).2) proof
  have second := Files.raw_refutation h es _ (Files.parsed_address es) first
  simpa only [←Nat.max_assoc, show max 3 6=6 from rfl] using second

theorem station_lower_bound (h : 0<n) (es : Edges n) {K : ℕ} (above : 6<K)
    (hard : ∀d, Refutes (IndicatorAxiom es) d → K≤d) {d}
    (proof : Refutes (StationAxiom (rot _) (SingleRailSAT.program (Files.word es))) d) : K≤3*d := by
  have := hard _ (station_refutation h es proof)
  omega

end PhysicalPnp.SingleRailPC
