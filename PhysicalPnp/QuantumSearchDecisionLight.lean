import PhysicalPnp.QuantumSearchDecisionBits
import PhysicalPnp.Locality

/-! A 24-state radius-one physical observer meets the light-cone lower
bound exactly for the paired public SAT inputs. The observation deadline
is length-dependent and the input is initially laid out one bit per cell. -/

namespace PhysicalPnp.QuantumSearchDecisionLight

open QuantumCoolingPinned (Bits)
open QuantumSearchDecisionRaw (raw decision single_bit)
open private ending ending_size from PhysicalPnp.QuantumSearchDecisionRaw
open private prefix_layout from PhysicalPnp.LastSymbolMachine
open private input_bit from PhysicalPnp.FiniteObservation

inductive Stage | quiet | first | second | capture | hold (b : Bool)
  deriving DecidableEq, Fintype

def bit : Mark→Bool
  | .bit b=>b
  | _=>false

def advance : Stage→Mark→Stage
  | .first,_=>.second
  | .second,_=>.capture
  | .capture,m=>.hold (bit m)
  | s,_=>s

/-- Marks shift one cell left per tick. A six-state latch at the origin
remembers the third arriving bit. Observation compares it with the bit at
the origin at the specified public tick. -/
def line : LocalDevice where
  State := Mark×Stage
  load origin m := (m,if origin then .first else .quiet)
  tick _ center right := (right.1,advance center.2 center.1)
  read cell := match cell.2 with | .hold b=>b==bit cell.1 | _=>false
  quiescent := rfl

theorem states : Fintype.card (Mark×Stage)=24 := by decide

private theorem stream (s : Word) (t : ℕ) (i : ℤ) :
    (evolve line.tick (line.start s) t i).1=layout s [] (i+t) := by
  induction t generalizing i with
  | zero => simp [line,LocalDevice.start,evolve]
  | succ t ih =>
    change (evolve line.tick (line.start s) t (i+1)).1=_
    rw [ih]; congr 1; omega

private theorem saved (s : Word) (b : Bool) (first : layout s [] 2=.bit b) (k : ℕ) :
    (evolve line.tick (line.start s) (3+k) 0).2=.hold b := by
  induction k with
  | zero =>
    change Stage.hold (bit ((evolve line.tick (line.start s) 2 0).1))=_
    rw [stream]; simp [first,bit]
  | succ k ih =>
    change advance ((evolve line.tick (line.start s) (3+k) 0).2) _=_
    rw [ih]; rfl

private theorem tape_bit (s : Word) (j : ℕ) (b : Bool) (h : s[j]?=some b) : layout s [] (j:ℤ)=.bit b := by
  obtain ⟨ok,eq⟩ := List.getElem?_eq_some_iff.mp h
  exact (input_bit s j ok).trans (congrArg Mark.bit eq)

theorem verdict (w : Bits (n+1)) (b : Bool) :
    line.output (raw w b) ((raw w b).length-4)=HistoryCNF.binarySATLanguage (raw w b) := by
  let s := raw w b
  have first := tape_bit s 2 (w 0) (QuantumSearchDecisionBits.first_bit w b)
  have final := tape_bit s (s.length-4) b (QuantumSearchDecisionBits.last_bit w b)
  have large := QuantumSearchDecisionBits.length_lower w b
  have time : s.length-4=3+(s.length-7) := by dsimp [s]; omega
  have fixed := saved s (w 0) first (s.length-7)
  rw [←time] at fixed
  have head := stream s (s.length-4) 0
  rw [zero_add,final] at head
  have cell : evolve line.tick (line.start s) (s.length-4) 0=(Mark.bit b,Stage.hold (w 0)) :=
    Prod.ext head fixed
  change line.read (evolve line.tick (line.start s) (s.length-4) 0)=_
  rw [cell]
  change (w 0==b)=_
  exact Bool.eq_iff_iff.mpr (beq_iff_eq.trans (decision w b).symm)

private theorem early (D : LocalDevice) (pre u v : Word) (t : ℕ) (small : t<pre.length) :
    D.output (pre++u) t=D.output (pre++v) t := by
  apply congrArg D.read
  apply causal_cone
  intro j _ hi
  have short : j<pre.length := by omega
  simp only [LocalDevice.start,prefix_layout pre u j short,prefix_layout pre v j short]

/-- Even choosing a different finite local rule and observer for each
width cannot produce both correct decisions before this common deadline. -/
theorem necessary (D : LocalDevice) (w : Bits (n+1)) (t : ℕ)
    (yes : D.output (raw w (w 0)) t=true) (no : D.output (raw w (!w 0)) t=false) :
    (raw w (w 0)).length-4≤t := by
  obtain ⟨pre,same⟩ := single_bit w
  rw [same] at yes no ⊢
  simp only [List.length_append,List.length_cons,ending_size] at *
  by_contra! tooSoon
  have fail := early D pre (w 0::ending) ((!w 0)::ending) t (by omega)
  rw [yes,no] at fail
  contradiction

end PhysicalPnp.QuantumSearchDecisionLight
