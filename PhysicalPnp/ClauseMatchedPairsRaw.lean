import PhysicalPnp.ClauseMatchedPairsModels
import PhysicalPnp.ClauseMatchedPairsLayout
import PhysicalPnp.HistoryWriterReduction
import PhysicalPnp.Transmission

/-! Publicly numbered sparse equations and detector pairs emitted from an
ordinary binary SAT file. The array-width and record bounds count the
explicit board. The finite decision specification enumerates states. -/
namespace PhysicalPnp.ClauseMatchedPairs

open Std.Sat
open LocalReferenceSpin (Formula literalCount)

def Board.relabel (B : Board V) (f : V→U) : Board U :=
  ⟨B.equations.map (fun e=>(e.1.map f,e.2)),B.sensors.map (fun p=>(f p.1,f p.2))⟩

private theorem parity_map (f : V→U) (x : U→Bool) (xs : List V) :
    parity x (xs.map f)=parity (x ∘ f) xs := by
  induction xs with
  | nil=>rfl
  | cons i is ih=>
    change (x (f i) ^^ parity x (is.map f))=(_ ^^ parity (x ∘ f) is)
    rw [ih]; rfl

theorem Board.check_relabel (B : Board V) (f : V→U) (x : U→Bool) :
    (B.relabel f).check x=B.check (x ∘ f) := by
  simp [Board.check,Board.relabel,List.all_map,Function.comp_def,parity_map]

structure Numbered where
  width : ℕ
  board : Board (Fin width)

def publish (F : Formula n) : Numbered :=
  ⟨(directory F).length,(compile F).relabel (numbering F)⟩

def write (w : Word) : Option Numbered := (SpectralRawFormula.parse w).map (fun p=>publish p.formula)

def numberedModels (B : Numbered) := {y : Fin B.width→Bool // B.board.check y=true}

def numberedEquiv (F : Formula n) : numberedModels (publish F) ≃ Solutions F where
  toFun y := ⟨y.val ∘ numbering F,(Board.check_relabel .. ▸ y.property)⟩
  invFun s := ⟨s.val ∘ (numbering F).symm,by
    change ((compile F).relabel _).check _=true
    rw [Board.check_relabel]
    convert s.property using 1
    congr 1; funext i; simp⟩
  left_inv y := Subtype.ext (by funext i; simp [Function.comp_apply])
  right_inv s := Subtype.ext (by funext i; simp [Function.comp_apply])

theorem numbered_count (F : Formula n) :
    Nat.card (numberedModels (publish F))=Fintype.card (ParsimoniousCNF.Models F) :=
  (Nat.card_congr (numberedEquiv F)).trans (count F)

theorem publish_iff (F : Formula n) :
    (∃y,(publish F).board.check y=true) ↔ ∃x,F.eval x=true := by
  have e := (numberedEquiv F).trans (modelsEquiv F)
  exact ⟨fun ⟨y,h⟩=>let v:=e ⟨y,h⟩; ⟨v.val,v.property⟩,
    fun ⟨x,h⟩=>let s:=e.symm ⟨x,h⟩; ⟨s.val,s.property⟩⟩

theorem numbered_matching (F : Formula n) :
    ((publish F).board.sensors.flatMap (fun p=>[p.1,p.2])).Nodup := by
  have mapped := (matching F).map (numbering F).injective
  simpa [publish,Board.relabel,List.flatMap_map,List.map_flatMap,Function.comp_def] using mapped

theorem raw_bounds (w : Word) (p : SpectralRawFormula.Packed) (ok : SpectralRawFormula.parse w=some p) :
    (publish p.formula).width≤2*w.length ∧
    (publish p.formula).board.equations.length+(publish p.formula).board.sensors.length≤2*w.length := by
  have ⟨names,bits⟩:=SpectralRawFormula.parse_budget w p ok
  have ⟨eqns,sensors⟩:=record_counts p.formula
  simp only [publish,Board.relabel,List.length_map,directory_length,eqns,sensors,literalCount]
  omega

theorem write_iff (w : Word) : HistoryCNF.BinarySAT w ↔
    ∃B,write w=some B ∧ ∃y,B.board.check y=true := by
  rw [SpectralRawFormula.parse_sat]
  cases h:SpectralRawFormula.parse w <;> simp [write,h,publish_iff]

def answer (w : Word) : Bool := match write w with
  | none=>false
  | some B=>(Transmission.assignments B.width).any B.board.check

theorem answer_eq (w : Word) : answer w=HistoryCNF.binarySATLanguage w := by
  apply Bool.eq_iff_iff.mpr
  rw [HistoryCNF.binarySATLanguage_correct,write_iff]
  cases h:write w <;> simp [answer,h,List.any_eq_true,Transmission.mem_assignments]

/-- The ordinary input here is the original SAT spelling. An ordinary
polynomial native decider for existence on precisely these publicly
specified boards would solve SAT on the same tape input. -/
theorem native_iff : InP answer ↔ PEqualsNP := by
  rw [show answer=HistoryCNF.binarySATLanguage from funext answer_eq]
  exact HistoryWriter.Reduction.raw_sat_iff

end PhysicalPnp.ClauseMatchedPairs
