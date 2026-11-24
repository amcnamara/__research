import PhysicalPnp.ClauseMatchedPairsSyndromeReader

/-! A solver may choose how to obtain its cell labels. A labeled reading
and completeness for the given cell order are enough to recover and check
a witness on the original raw file. -/
namespace PhysicalPnp.ClauseMatchedPairs.Syndrome

open ClauseSyndrome (Cell Choice Signal reading outputs)
open SpectralRawFormula (Packed)
open LocalReferenceSpin (Formula)

structure Backend where
  run : {r : ℕ}→List (List (Cell r))→Signal r→Option (List Choice)
  sound : ∀{r} (gs : List (List (Cell r))) t ks, run gs t=some ks → reading gs.flatten ks=some t
  complete : ∀{r} (gs : List (List (Cell r))) t, (run gs t).isSome=true ↔ t∈outputs gs.flatten

variable {F : Formula n}

def Backend.model (B : Backend) (P : Plan F) :=
  (B.run P.cells (physicalTarget F)).map (restore F P.blocks.flatten)

theorem Backend.model_sound (B : Backend) (P : Plan F) (x : Fin n→Bool) (yes : B.model P=some x) :
    F.eval x=true := by
  obtain ⟨ks,ok,rfl⟩:=Option.map_eq_some_iff.mp yes
  apply restore_sat F P.blocks.flatten P.covers
  rw [←P.flatten_cells]
  exact B.sound _ _ _ ok

theorem Backend.model_complete (B : Backend) (P : Plan F) :
    (B.model P).isSome=true ↔ ∃x,F.eval x=true := by
  have map_some {α β : Type} (f : α→β) (v : Option α) : (v.map f).isSome=v.isSome := by cases v <;> rfl
  rw [Backend.model,map_some,B.complete,P.flatten_cells,arranged_target F _ P.covers]

def readUsing (B : Backend) (selectPlan : Planner) (w : Word) : Option Word := do
  let p←SpectralRawFormula.parse w
  let x←B.model (selectPlan p)
  render w p x

theorem using_checked (B : Backend) (selectPlan : Planner) (w bits : Word) (h : readUsing B selectPlan w=some bits) :
    BinarySATVerifier.accepts w bits=true := by
  obtain ⟨p,parsed,h⟩:=Option.bind_eq_some_iff.mp h
  obtain ⟨x,ok,emit⟩:=Option.bind_eq_some_iff.mp h
  have valid:=mask_accepts w p parsed x (B.model_sound _ _ ok)
  have eq:mask w p x=bits := Option.some.inj (by simpa [render,valid] using emit)
  exact eq ▸ valid

theorem using_complete (B : Backend) (selectPlan : Planner) (w : Word) :
    (readUsing B selectPlan w).isSome=true ↔ HistoryCNF.BinarySAT w := by
  rw [SpectralRawFormula.parse_sat]
  cases parsed:SpectralRawFormula.parse w with
  | none=>simp [readUsing,parsed]
  | some p=>
    simp only [Option.some.injEq,exists_eq_left']
    rw [←B.model_complete (selectPlan p)]
    cases ok:B.model (selectPlan p) with
    | none=>simp [readUsing,parsed,ok]
    | some x=>simp [readUsing,parsed,ok,render,mask_accepts w p parsed x (B.model_sound _ _ ok)]

def originalBackend : Backend where
  run gs t := (ClauseSyndrome.build gs).run t
  sound := ClauseSyndrome.sound
  complete := ClauseSyndrome.complete

@[simp] theorem original (selectPlan : Planner) (w : Word) :
    readUsing originalBackend selectPlan w=readWith selectPlan w := rfl

end PhysicalPnp.ClauseMatchedPairs.Syndrome
