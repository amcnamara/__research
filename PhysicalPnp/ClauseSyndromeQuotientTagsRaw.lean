import PhysicalPnp.ClauseSyndromeQuotientTags
import PhysicalPnp.ClauseMatchedPairsSyndrome

/-! The zero-private-target compiler preserves each solution, doubles the
number of cells, adds two readings and four physical incidences per cell,
and leaves the binary-pivot preprocessor with no admissible first step.
The statement applies to every raw input handled by the SAT parser. -/
namespace PhysicalPnp.ClauseSyndrome.Quotient.Tags

open Fiber (prependBit)
open scoped symmDiff

private theorem regular (c : Cell r) :
    binary c=none ↔ c.left≠∅ ∧ c.right≠∅ ∧ c.right≠c.left := by
  have tag:=binary_iff c
  cases h : binary c <;> simp only [h,Option.isSome_none,Option.isSome_some,Bool.false_eq_true,iff_false_left,
    true_iff,Option.some_ne_none,eq_self,not_or] at tag ⊢ <;> tauto

private theorem head_regular (c : Cell r) : binary (headCell c)=none := by
  have z : (∅ : Signal (r+2))=pack false false (∅ : Signal r) := extend_zero.symm
  apply (regular _).mpr
  change stamp .left c.left≠∅ ∧ stamp .right c.right≠∅ ∧ stamp .right c.right≠stamp .left c.left
  rw [z]
  simp [stamp,pack_inj]

private theorem extend_regular (c : Cell r) (h : binary c=none) : binary (Tile.liftCell extendBits c)=none := by
  obtain ⟨l,d,ne⟩:=(regular c).mp h
  have inj : Function.Injective (extendBits (r:=r)) := fun _ _ e=>(pack_inj _ _ _ _ _ _).mp e |>.2.2
  exact (regular _).mpr ⟨fun e=>l (inj (e.trans extend_zero.symm)),
    fun e=>d (inj (e.trans extend_zero.symm)),fun e=>ne (inj e)⟩

theorem no_pivots (cs : List (Cell r)) : ∀c∈board cs,binary c=none := by
  induction cs with
  | nil=>simp [board]
  | cons v cs ih=>
    intro c mem
    simp only [board,List.mem_cons] at mem
    rcases mem with rfl|rfl|rest
    · exact head_regular _
    · exact head_regular _
    · obtain ⟨b,m,rfl⟩:=List.mem_map.mp rest
      exact extend_regular b (ih b m)

theorem fixed (cs : List (Cell r)) (t : Signal (width r cs.length)) :
    prepare (board cs) t=.last (board cs) t := unchanged _ _ (no_pivots cs)

def undouble : List Choice→Option (List Choice)
  | []=>some []
  | a::b::ks=>if a=b then (undouble ks).map (a::·) else none
  | [_]=>none

@[simp] theorem undouble_double (ks : List Choice) : undouble (double ks)=some ks := by
  induction ks with | nil=>rfl | cons a ks ih=>simp [undouble,double,ih]

theorem extract (cs : List (Cell r)) (ks : List Choice) (t : Signal r)
    (hit : reading (board cs) ks=some (encode cs.length t)) :
    ∃ls,undouble ks=some ls ∧ reading cs ls=some t := by
  obtain ⟨ls,rfl,ok⟩:=(faithful ..).mp hit
  exact ⟨ls,undouble_double ls,ok⟩

def incidences : List (Cell r)→ℕ
  | []=>0
  | c::cs=>c.left.card+c.right.card+incidences cs

private theorem prefix_card (b : Bool) (s : Signal r) :
    (prependBit b s).card=s.card+(if b then 1 else 0) := by
  cases b <;> simp [prependBit,Finset.card_insert_of_not_mem,Finset.mem_map,Fin.succ_ne_zero]

@[simp] theorem extend_card (s : Signal r) : (extendBits s).card=s.card := by
  simp [extendBits,pack,prefix_card]

private theorem encode_card (n : ℕ) (s : Signal r) : (encode n s).card=s.card := by
  induction n with | zero=>rfl | succ n ih=>simp [encode,ih]

private theorem shift_count (cs : List (Cell r)) :
    incidences (cs.map (Tile.liftCell extendBits))=incidences cs := by
  induction cs with | nil=>rfl | cons c cs ih=>simp [incidences,Tile.liftCell,ih]

theorem entries (cs : List (Cell r)) : incidences (board cs)=incidences cs+4*cs.length := by
  induction cs with
  | nil=>rfl
  | cons c cs ih=>
    simp only [board,incidences,shift_count,ih,List.length_cons]
    simp [headCell,repeatCell,stamp,pack,Tile.liftCell,prefix_card,encode_card]
    omega

open ClauseMatchedPairs.Syndrome (physicalTarget physicalCells)
open LocalReferenceSpin (Formula)

theorem formula_iff (F : Formula n) :
    encode (physicalCells F).length (physicalTarget F)∈outputs (board (physicalCells F)) ↔ ∃x,F.eval x=true :=
  (target_iff ..).trans (ClauseMatchedPairs.Syndrome.target_iff F)

theorem raw_target (w : Word) : HistoryCNF.BinarySAT w ↔
    ∃p,SpectralRawFormula.parse w=some p ∧
      encode (physicalCells p.formula).length (physicalTarget p.formula)∈outputs (board (physicalCells p.formula)) := by
  simp only [target_iff,ClauseMatchedPairs.Syndrome.raw_target]

end PhysicalPnp.ClauseSyndrome.Quotient.Tags
