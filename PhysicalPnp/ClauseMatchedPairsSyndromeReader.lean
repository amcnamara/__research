import PhysicalPnp.ClauseMatchedPairsSyndromeWitness
import PhysicalPnp.ClauseSyndromeReader
import PhysicalPnp.VerifierMaskRigidityRaw

/-! The block reader searches for a raw SAT occurrence mask. Every cell
retains its source label through arbitrary regroupings. The returned mask
is checked on the original file, including its written variable spellings. -/
namespace PhysicalPnp.ClauseMatchedPairs.Syndrome

open LocalReferenceSpin (Formula)
open ClauseSyndrome (Cell Choice build)
open SpectralRawFormula (Packed)

/-- A partition may also permute cells. Equal-valued sensor columns retain
distinct names, so their recovered choices can be applied to the right sites. -/
structure Plan (F : Formula n) where
  blocks : List (List (Group F))
  covers : blocks.flatten.Perm (groups F)

variable {F : Formula n}

def Plan.cells (P : Plan F) : List (List (Cell (compile F).equations.length)) := P.blocks.map (arrangedCells F)

theorem Plan.flatten_cells (P : Plan F) : P.cells.flatten=arrangedCells F P.blocks.flatten := by
  simp [Plan.cells,arrangedCells,List.map_flatten]; rfl

def triples : List α→List (List α)
  | []=>[]
  | [a]=>[[a]]
  | [a,b]=>[[a,b]]
  | a::b::c::xs=>[a,b,c]::triples xs

theorem triples_flat (xs : List α) : (triples xs).flatten=xs := by
  induction xs using triples.induct <;> simp_all [triples]

theorem triples_small (xs : List α) (ys : List α) (mem : ys∈triples xs) : ys.length≤3 := by
  induction xs using triples.induct <;> simp_all [triples]
  rcases mem with rfl|tail
  · simp
  · exact ‹_ → ys.length≤3› tail

def defaultPlan (F : Formula n) : Plan F := ⟨triples (groups F),by rw [triples_flat]⟩

/-- Adapter for public planners operating on cell indices. -/
def indexPlan (F : Formula n) (ids : List (List (Fin (groups F).length)))
    (cover_ : ids.flatten.Perm (List.finRange (groups F).length)) : Plan F where
  blocks:=ids.map (List.map (groups F).get)
  covers:=by
    have order:=(cover_.map (groups F).get)
    have back : (List.finRange (groups F).length).map (groups F).get=groups F := by
      rw [←List.ofFn_id,List.map_ofFn]; simp
    simpa only [←List.map_flatten,back] using order

def Plan.solve (P : Plan F) : Option (Fin n→Bool) := ((build P.cells).run (physicalTarget F)).map
  (restore F P.blocks.flatten)

theorem Plan.sound (P : Plan F) (x : Fin n→Bool) (found : P.solve=some x) : F.eval x=true := by
  obtain ⟨ks,hit,rfl⟩:=Option.map_eq_some_iff.mp found
  apply restore_sat F P.blocks.flatten P.covers
  rw [←P.flatten_cells]
  exact ClauseSyndrome.sound _ _ _ hit

theorem Plan.complete (P : Plan F) : P.solve.isSome=true ↔ ∃x,F.eval x=true := by
  have map_some {α β : Type} (f : α→β) (v : Option α) : (v.map f).isSome=v.isSome := by
    cases v <;> rfl
  rw [Plan.solve,map_some,ClauseSyndrome.complete,P.flatten_cells,arranged_target F _ P.covers]

def mask (w : Word) (p : Packed) (x : Fin p.names.length→Bool) :=
  VerifierMaskRigidity.fullMask w (SpectralRawFormula.extend p x)

theorem mask_accepts (w : Word) (p : Packed) (parsed : SpectralRawFormula.parse w=some p)
    (x : Fin p.names.length→Bool) (ok : p.formula.eval x=true) :
    BinarySATVerifier.accepts w (mask w p x)=true := by
  obtain ⟨F,h,rfl⟩:=(SpectralRawFormula.parse_eq ..).mp parsed
  apply VerifierMaskRigidity.fullMask_accepts w F h
  apply (HotReadout.violations_zero ..).mp
  rw [SpectralRawFormula.extend_energy]
  change HotReadout.violations (SpectralRawFormula.pack F).formula x=0
  exact (HotReadout.violations_zero ..).mpr ok

abbrev Planner := (p : Packed)→Plan p.formula

def render (w : Word) (p : Packed) (x : Fin p.names.length→Bool) : Option Word :=
  let bits:=mask w p x
  if BinarySATVerifier.accepts w bits then some bits else none

def readWith (selectPlan : Planner) (w : Word) : Option Word := do
  let p←SpectralRawFormula.parse w
  let x←(selectPlan p).solve
  render w p x

theorem checked (selectPlan : Planner) (w bits : Word) (found : readWith selectPlan w=some bits) :
    BinarySATVerifier.accepts w bits=true := by
  obtain ⟨p,_,h⟩:=Option.bind_eq_some_iff.mp found
  obtain ⟨x,_,emit⟩:=Option.bind_eq_some_iff.mp h
  by_cases valid:BinarySATVerifier.accepts w (mask w p x)=true
  · have eq:mask w p x=bits := Option.some.inj (by simpa [render,valid] using emit)
    exact eq ▸ valid
  · simp [render,valid] at emit

theorem malformed (selectPlan : Planner) (w : Word) (bad : SpectralRawFormula.parse w=none) :
    readWith selectPlan w=none := by simp [readWith,bad]

private theorem present (selectPlan : Planner) (w : Word) (p : Packed) (parsed : SpectralRawFormula.parse w=some p) :
    (readWith selectPlan w).isSome=(selectPlan p).solve.isSome := by
  cases result:(selectPlan p).solve with
  | none=>simp [readWith,parsed,result]
  | some x=>
    have verified:=mask_accepts w p parsed x ((selectPlan p).sound x result)
    simp [readWith,render,parsed,result,verified]

theorem complete (selectPlan : Planner) (w : Word) :
    (readWith selectPlan w).isSome=true ↔ HistoryCNF.BinarySAT w := by
  rw [SpectralRawFormula.parse_sat]
  cases h:SpectralRawFormula.parse w with
  | none=>simp [malformed selectPlan w h]
  | some p=>rw [present selectPlan w p h,(selectPlan p).complete]; simp

theorem none_iff (selectPlan : Planner) (w : Word) :
    readWith selectPlan w=none ↔ ¬HistoryCNF.BinarySAT w := by
  rw [←complete selectPlan w]
  cases readWith selectPlan w <;> simp

def read := readWith (fun p=>defaultPlan p.formula)

theorem read_checked (w bits : Word) (found : read w=some bits) : BinarySATVerifier.accepts w bits=true :=
  checked _ _ _ found

theorem read_complete (w : Word) : (read w).isSome=true ↔ HistoryCNF.BinarySAT w := complete _ w

end PhysicalPnp.ClauseMatchedPairs.Syndrome
