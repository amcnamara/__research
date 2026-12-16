import SafeFindWires

namespace SafeFind.Raw
open Print Strip TwoIndependentStripReadings
local instance : Neg F := ⟨fun x => 0-x⟩
open ProgrammedMatchingStrip (rail code entry finish wire emit)

abbrev Duo := F × F

def trackA (s e : Bool) : Lineup :=
  hold (ProgrammedMatchingStrip.emit (code s e) ++ resetter ++ pads 1) ++
    [(0,0,0,0,none),(0,0,0,0,none),rule O,rule (empty 0 0 1)] ++ hold (resetter ++ pads 2)

def trackB (s : Bool) : Lineup :=
  let a := rail s
  hold ([O,empty 0 0 (2*a),empty 0 a 0] ++ wire a) ++
    [(0,0,0,0,none),(0,0,0,2,none),(0,0,2*a,-a,some 0)] ++
    hold ([empty 0 (2*a) 0,O,empty a a 0,empty 0 a 0] ++ wire a)

def trackC : Lineup :=
  quiet 6 ++ [rule O,rule O,(1,0,1,0,none),rule (empty 0 1 0)] ++ hold (resetter ++ pads 4)

def qA (s e : Bool) (x : Duo) : Levels :=
  let c := code s e
  [0,c,-c,0,0,0,0,0,x.1,x.2,0,0,0,0,0,0,0,0]
def qB (y : Duo) : Levels := [0,0,0,0,0,0,0,y.1,y.2,0,0,0,0,0,0,0,0,0]
def qC (t : F) : Levels := [0,0,0,0,0,0,0,0,-t,0,0,0,0,0,0,0,0,0]

def near (x : Cross) : Duo := (x.1,x.2.1)
def far (x : Cross) : Duo := x.2.2
def both (x y : Duo) : Cross := (x.1,x.2,y)

theorem zero_shift : ∀ a : F, a+0=a := by decide
theorem shift_min : ∀ a b : F, a+(0-b)=a-b := by decide
theorem shift_two : ∀ a : F, a+2=a-1 := by decide

theorem wire_iff {s : Spec} {p q : F} {c : Column}
    {ss : Lineup} {ps qs : Levels} {l : List Column} :
    Linked (s::ss) (p::ps) (q::qs) (c::l) ↔
      c=unpack s p q ∧ Fits s q ∧ Linked ss ps qs l := by
  constructor
  · intro h
    cases h with | cons k h => exact ⟨rfl,k,h⟩
  · rintro ⟨rfl,ok,t⟩
    exact .cons ok t

theorem closed : Linked [] [] [] [] := .nil

theorem wind_a (s e : Bool) (u : F) (x : Cross) :
    Linked (trackA s e) (qC u) (qA s e (near x)) (firstBlock s e u x) := by
  simp [trackA,hold,firstBlock,ProgrammedMatchingStrip.emit,resetter,pads,U,rule,O,empty,qC,qA,near,
    wire_iff,unpack,Fits,closed,zero_shift,List.replicate_succ]

theorem wind_b (s e : Bool) (x : Cross) :
    Linked (trackB s) (qA s e (near x)) (qB (far x)) (testBlock s e x) := by
  have e : ∀ u v : F, u + -v = u-v := by decide
  simp [trackB,hold,testBlock,wire,rule,O,empty,qA,qB,near,far,
    wire_iff,unpack,Fits,closed,zero_shift,e,shift_two]

theorem wind_c (t : F) (x : Cross) :
    Linked trackC (qB (far x)) (qC t) (lastBlock t x) := by
  simp [trackC,hold,lastBlock,G,quiet,pads,resetter,rule,O,empty,qC,qB,far,
    wire_iff,unpack,Fits,closed,zero_shift,List.replicate_succ]

#print axioms wind_b
end SafeFind.Raw
