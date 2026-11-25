import PhysicalPnp.WiringCrossedNames
import PhysicalPnp.WiringCrossedReadout
import PhysicalPnp.ClauseLocalBlocksParse

/-! Exact recognition on arbitrary binary spellings. Coordinates may be
renamed by any injection. The public order of the four clause records per
junction and the three junctions per station is used during reconstruction. -/
namespace PhysicalPnp.WiringCrossedNames

open Std.Sat
open SharingCircle (Site rot)
open WiringCrossed (Program wires file)
open WiringResidue (Wiring formula)

def Valid (W : Wiring ℕ) (reg : Registration k) : Prop :=
    (∀i j,reg.name i=reg.name j → i=j) ∧ layout reg.programs.get reg.name=W

instance (W : Wiring ℕ) (reg : Registration k) : Decidable (Valid W reg) := by
  unfold Valid;infer_instance

def registerAt (k : ℕ) (W : Wiring ℕ) : Option (Registration k) :=
  let reg:=recover k W
  if Valid W reg then some reg else none

def register (W : Wiring ℕ) : Option (Σ k,Registration k) :=
  let k:=W.length/36
  (registerAt k W).map (Sigma.mk k)

def recognize (w : Word) : Option (Σ k,Registration k) := do
  let F ← HistoryCNF.parse w
  let W ← WiringTernary.parseRows F
  register W

theorem register_correct (W : Wiring ℕ) (k) (r : Registration k) (ok : register W=some ⟨k,r⟩) :
    Valid W r := by
  unfold register at ok
  dsimp only at ok
  cases hr:registerAt (W.length/36) W with
  | none=>simp [hr] at ok
  | some a=>
    have same : (⟨W.length/36,a⟩ : Σ k,Registration k)=⟨k,r⟩:=by simpa [hr] using ok
    cases same
    unfold registerAt at hr
    dsimp only at hr
    split at hr
    · obtain rfl:=Option.some.inj hr
      assumption
    · contradiction

theorem register_exact (ps : Program k) (name : Site (12*k)→ℕ) (inj : Function.Injective name) :
    register (layout ps name)=some ⟨k,packed ps name⟩ := by
  unfold register
  rw [layout_length,Nat.mul_div_cancel_left _ (by decide : 0<36)]
  have complete : Valid (layout ps name) (packed ps name) := by
    unfold Valid;rw [packed_program,packed_name];exact ⟨fun _ _ h=>inj h,rfl⟩
  simp [registerAt,recover_exact ps name inj,complete]

/-- An arbitrary numeric spelling, including redundant zero digits, is
accepted whenever the ordinary public parser decodes the renamed records. -/
theorem recognize_exact (ps : Program k) (name : Site (12*k)→ℕ) (inj : Function.Injective name)
    (w : Word) (presentation : HistoryCNF.parse w=some ((SharingCircle.formula (rot _) (wires ps)).relabel name)) :
    recognize w=some ⟨k,packed ps name⟩ := by
  rw [←layout_formula] at presentation
  simp [recognize,presentation,WiringTernary.parse_formula,register_exact ps name inj]

theorem recognize_sound (w : Word) (k) (r : Registration k) (got : recognize w=some ⟨k,r⟩) :
    Function.Injective r.name ∧ HistoryCNF.parse w=
      some ((SharingCircle.formula (rot _) (wires r.programs.get)).relabel r.name) := by
  cases pf:HistoryCNF.parse w with
  | none=>simp [recognize,pf] at got
  | some F=>
    cases pw:WiringTernary.parseRows F with
    | none=>simp [recognize,pf,pw] at got
    | some W=>
      obtain ⟨inj,valid⟩:=register_correct W k r (by simpa [recognize,pf,pw] using got)
      exact ⟨fun _ _=>inj _ _,by rw [←layout_formula,valid,WiringTernary.parseRows_eq _ _ pw]⟩

theorem sat_relabel (ps : Program k) (name : Site (12*k)→ℕ) (inj : Function.Injective name) (w : Word)
    (presentation : HistoryCNF.parse w=some ((SharingCircle.formula (rot _) (wires ps)).relabel name)) :
    HistoryCNF.BinarySAT w ↔ HistoryCNF.BinarySAT (file ps) := by
  rw [WiringCrossed.file,SharingCircle.word_iff]
  constructor
  · rintro ⟨F,hF,a,ok⟩
    rw [presentation,Option.some.injEq] at hF;subst F
    exact ⟨_,SharingCircle.reduced_of_checks _ ((SharingCircle.eval_iff ..).mp (by simpa only [CNF.eval_relabel] using ok))⟩
  · rintro ⟨a,ok⟩
    let extended:=Function.extend name (SharingCircle.lift a) (fun _=>false)
    refine ⟨_,presentation,extended,?_⟩
    rw [CNF.eval_relabel,show extended ∘ name=SharingCircle.lift a from funext (fun i=>inj.extend_apply (SharingCircle.lift a) (fun _=>false) i)]
    exact (SharingCircle.eval_iff ..).mpr (SharingCircle.checks_lift a ok)

/-- The scalar field computation reuses the recovered matrix. `none` is a
failed recognition. A returned `false` certifies unsatisfiability. -/
def read (w : Word) : Option Bool :=
  (recognize w).map (fun reg=>decide (WiringCrossed.coefficient reg.2.programs.get≠0))

theorem read_verdict (w : Word) (k) (r : Registration k) (got : recognize w=some ⟨k,r⟩) :
    (read w=some true ↔ HistoryCNF.BinarySAT w) ∧ (read w=some false ↔ ¬HistoryCNF.BinarySAT w) := by
  obtain ⟨inj,pres⟩:=recognize_sound w k r got
  have text:=(sat_relabel _ _ inj _ pres).trans (WiringCrossed.coefficient_iff _).symm
  simp [read,got,text]

end PhysicalPnp.WiringCrossedNames
