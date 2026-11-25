import PhysicalPnp.SingleRailPCRoute
import PhysicalPnp.SingleRailPCPackets
import PhysicalPnp.SingleRailTapeWriter

/-! Polynomial-calculus simulation for the actual binary output of the
single-head ring compiler on any parsed, nonempty-row three-CNF. -/
namespace PhysicalPnp.SingleRailPC

open Std.Sat (CNF)
open SharingCircle (Triple rot)
open WiringSATTriples (board source numbering)
open WiringTripleRouting (rail copy)
open TernaryGridPC MvPolynomial
open TernaryGridPC.Files (ClauseAxiom falseProduct)

def readNumber (e : V≃Fin m) (vals : V→Wire I) (j : ℕ) : Wire I :=
  if h:j<m then vals (e.symm ⟨j,h⟩) else .bit false

@[simp] theorem read_address (e : V≃Fin m) (vals : V→Wire I) (v : V) :
    readNumber e vals (e v).val=vals v := by simp [readNumber,(e v).isLt]

private theorem read_width (e : V≃Fin m) (vals : V→Wire I) (small : ∀v,(vals v).width≤3) (j) :
    (readNumber e vals j).width≤3 := by
  unfold readNumber
  split <;> first | exact small _ | exact Nat.zero_le _

def original (w : Word) : CNF ℕ := (source w).formula.relabel (source w).names.get

theorem original_eq (w : Word) (G : CNF ℕ) (parse : HistoryCNF.parse w=some G) (good : []∉G) :
    original w=G := by
  let p := SpectralRawFormula.pack G
  have restored : p.formula.relabel p.names.get=G := SpectralRawFormula.restore G
  have none : []∉p.formula := by
    intro bad
    apply good
    rw [←restored]
    exact List.mem_map.mpr ⟨[],bad,rfl⟩
  have src : source w=p := by
    simp [source,SpectralRawFormula.parse,parse,WiringSATTriples.clean,←show p=SpectralRawFormula.pack G from rfl,none]
  unfold original
  rw [src]
  exact restored

def denseWire (w : Word) := readNumber (numbering (source w).formula)
  (gadget (source w).names.get (source w).formula)

def stationWire (w : Word) :=
  installed (rail (board w)) (routed (board w) (denseWire w))

def printedWire (w : Word) : ℕ→Wire ℕ := readNumber finProdFinEquiv (expanded (stationWire w))

private theorem dense_width (w : Word) (small : ∀c∈original w,c.length≤3)
    (j : ℕ) : (denseWire w j).width≤3 := by
  apply read_width
  apply gadget_width _ _ (by decide : 1≤3)
  intro c hc
  have here : c.relabel (source w).names.get ∈ original w := List.mem_map.mpr ⟨c,hc,rfl⟩
  simpa [CNF.Clause.relabel] using small _ here

theorem station_width (w : Word) (small : ∀c∈original w,c.length≤3)
    (j : Fin (SingleRailSAT.stations w)) : (stationWire w j).width≤3 :=
  installed_width _ _ (routed_width _ _ (dense_width w small)) j

theorem printed_width (w : Word) (small : ∀c∈original w,c.length≤3) (j : ℕ) :
    (printedWire w j).width≤3 :=
  read_width _ _ (expanded_width _ (station_width w small)) j

private theorem dense_rows (w : Word) (r : Triple ℕ) (hr : r∈board w) :
    Allowed (original w) (defect (fun v=>(denseWire w v).val) r) := by
  obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hr
  let f := numbering (source w).formula
  change Allowed (original w)
    ((readNumber f _ (f u.a).val).val + (readNumber f _ (f u.b).val).val +
     (readNumber f _ (f u.c).val).val - 1)
  rw [read_address,read_address,read_address]
  exact gadget_rows _ _ u hu

theorem station_rows (w : Word) (i : Fin (SingleRailSAT.stations w)) :
    Allowed (original w) (defect (fun v=>(stationWire w v).val)
      (cycleRow (rot _) (SingleRailSAT.program w) i)) :=
  installed_rows _ _ _ (Or.inl rfl : Allowed (original w) 0)
    (routed_rows _ _ (Or.inl rfl : Allowed (original w) 0) (dense_rows w)) i

private theorem printed_parse (w : Word) :
    HistoryCNF.parse (SingleRailSAT.tapeFile w) =
      some ((SharingCircle.formula (rot _) (SingleRailSAT.program w)).relabel
        (fun u=>(finProdFinEquiv u).val)) := by
  rw [SingleRailSAT.tapeFile_eq,SingleRailSAT.file_eq,SharingCircle.word,HistoryCNF.parse_serialize]
  simp [SharingCircle.coded,Function.comp_def]

theorem printed_inputs (w : Word) (H : CNF ℕ) (parse : HistoryCNF.parse (SingleRailSAT.tapeFile w)=some H)
    (small : ∀c∈original w,c.length≤3) (p : Poly ℕ) (given : ClauseAxiom H p) :
    Derives (ClauseAxiom (original w)) 9 (aeval (fun j=>(printedWire w j).val) p) := by
  rw [printed_parse] at parse
  obtain rfl:=Option.some.inj parse
  cases given with
  | boolean j =>
    simpa using (printedWire w j).boolean (source_zero _) (source_bit _)
      (by have := printed_width w small j; omega)
  | clause member =>
    obtain ⟨c,hc,rfl⟩:=List.mem_map.mp member
    rw [Files.falseProduct_relabel, aeval_rename]
    let x := expanded (stationWire w)
    change Derives _ 9 (aeval (fun z=>(readNumber finProdFinEquiv x (finProdFinEquiv z).val).val)
      (falseProduct c))
    have collapse : (fun z : SharingCircle.Site (SingleRailSAT.stations w) =>
        (readNumber finProdFinEquiv x (finProdFinEquiv z).val).val) = fun z => (x z).val :=
      funext fun z => congrArg Wire.val (read_address finProdFinEquiv x z)
    rw [collapse]
    obtain ⟨i,_,hc⟩:=List.mem_flatMap.mp hc
    have row (k : Fin 3) (member : c∈(SharingCircle.triple (rot _) (SingleRailSAT.program w) (i,k)).rows) :
        Derives (ClauseAxiom (original w)) 9 (aeval (fun z=>(x z).val) (falseProduct c)) :=
      packet_line _ _ c member (source_zero _) (source_bit _)
        (expanded_width _ (station_width w small))
        (source_defect _ small _ (expanded_rows _ _ _ (Or.inl rfl) (station_rows w) (i,k)))
    rcases List.mem_append.mp hc with h|h
    · rcases List.mem_append.mp h with h|h
      · exact row 0 h
      · exact row 1 h
    · exact row 2 h

/-- A degree bound for every actual ring proof, including arbitrary extra
numeric variables mentioned by the proof's multiplication rule. -/
theorem compiler_refutation (w : Word) (G H : CNF ℕ) (read : HistoryCNF.parse w=some G)
    (nonempty : []∉G) (width : ∀c∈G,c.length≤3)
    (printed : HistoryCNF.parse (SingleRailSAT.tapeFile w)=some H) {d}
    (proof : Refutes (ClauseAxiom H) d) : Refutes (ClauseAxiom G) (max 9 (3*d)) := by
  have orig := original_eq w G read nonempty
  have small : ∀c∈original w,c.length≤3 := orig ▸ width
  simpa [orig] using simulate (printedWire w) 3 9 (printed_width w small)
    (printed_inputs w H printed small) proof

end PhysicalPnp.SingleRailPC
