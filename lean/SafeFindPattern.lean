import SafeFindBands

/-! Independent trits at the five free positions. They need not be
Boolean encodings. Output positions not listed are pinned. -/
namespace SafeFind.Print
open TwoIndependentStripReadings Strip
open ProgrammedMatchingStrip (code flag rail)
local instance : Neg F := ⟨fun x => 0-x⟩

abbrev Line := ℕ → F
abbrev Cross := F × F × F × F
abbrev Crossings := ℕ → Cross
def railsAt (v : Word) (j : ℕ) : F := rail (bit v j)
def loops (w : Line) (j : ℕ) : Cross := (w j+1,w j,w j,w j)
def pads (n : ℕ) := List.replicate n (empty 1 1 1)
def leading (f : Bool) := if f then resetter ++ pads 1 else pads 5

def firstBlock (s e : Bool) (u : F) (x : Cross) :=
  ProgrammedMatchingStrip.emit (code s e) ++ resetter ++ pads 1 ++ U u x.1 x.2.1 ++
    resetter ++ pads 2
def testBlock (s e : Bool) (x : Cross) :=
  let a := rail s
  let c := code s e
  [(O), (0,0,2*a,c,0), (0,a,0,-c,0)] ++ ProgrammedMatchingStrip.wire a ++
    [(0,0,0,0,x.2.2.1), (0,0,0,x.1-1,x.2.2.2), (0,0,2*a,x.2.1-a,0),
      empty 0 (2*a) 0, O, empty a a 0, empty 0 a 0] ++ ProgrammedMatchingStrip.wire a
def lastBlock (t : F) (x : Cross) := pads 6 ++ G t x.2.2.1 x.2.2.2 ++ resetter ++ pads 4

def rowA (k b : ℕ) (r : Row) (f : Bool) (u : Line) (x : Crossings) :=
  leading f ++ (List.range b).flatMap
    (fun j => firstBlock r.1 (enabled r j) (u j) (x j)) ++ pads (k-(18*b+5))
def rowB (k b : ℕ) (r : Row) (x : Crossings) :=
  pads 4 ++ [ProgrammedMatchingStrip.entry r.1] ++
  (List.range b).flatMap (fun j => testBlock r.1 (enabled r j) (x j)) ++
    [ProgrammedMatchingStrip.finish r.1] ++ resetter ++ pads (k-(18*b+10))
def rowC (k b : ℕ) (t : Line) (x : Crossings) :=
  pads 5 ++ (List.range b).flatMap
    (fun j => lastBlock (t j) (x j)) ++ pads (k-(18*b+5))

def pattern (k b : ℕ) (r : Row) (f : Bool) (u t : Line) (x : Crossings) :=
  rowA k b r f u x ++ rowB k b r x ++ rowC k b t x

theorem pad_map (n : ℕ) : (blankN n).map col = pads n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold blankN at *
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.map_append,ih,
      pads,pads,List.replicate_succ']
    rfl

theorem canonical_test (s e b : Bool) : testBlock s e (rail b+1,rail b,rail b,rail b) =
    ProgrammedMatchingStrip.test s e b b := by
  cases s <;> cases e <;> cases b <;> rfl

theorem canonical (k : ℕ) (v : Word) (r : Row) (f : Bool) :
    (bands k v r f).map col =
      pattern k v.length r f (railsAt v) (railsAt v) (loops (railsAt v)) := by
  have lead : (beginRow f).map col = leading f := by
    cases f
    · exact pad_map _
    · rw [beginRow,if_pos rfl,List.map_append,lock,blank,trail_map,trail_map]
      rfl
  simp only [bands,bandA,bandB,bandC,pattern,rowA,rowB,rowC,List.map_append,lead,
    List.map_flatMap,dist,gate,ret,distribute,visit,returnBit,openTest,shut,lock,blank,pad_map,
    trail_map,firstBlock,lastBlock,loops,railsAt,canonical_test]
  rfl

end SafeFind.Print
