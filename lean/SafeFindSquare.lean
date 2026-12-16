import SafeFindPath

/-! A single square. The first inner edge gains one unit at its head.
Short options arrive with the +1 shift and depart with the +2 shift
in the raw colour numbering. -/
namespace SafeFind.Print
open TwoIndependentStripReadings

abbrev Tile := F × F × F × F

def apart (x y z : F) := !(x == y || y == z || z == x)

def rainbow (x y z t : F) (u : Tile) :=
  apart x (u.1+1) u.2.2.1 &&
  apart (y+1) u.2.1 u.2.2.2 &&
  apart z u.1 u.2.1 &&
  apart (t+2) u.2.2.1 u.2.2.2

def fill (x z t a : F) : Tile :=
  let b := 0-z-a
  let c := 0-x-(a+1)
  let d := 0-(t+2)-c
  (a,b,c,d)

def tile (x y z t : F) : Tile :=
  if rainbow x y z t (fill x z t 0) then fill x z t 0
  else if rainbow x y z t (fill x z t 1) then fill x z t 1
  else fill x z t 2

set_option maxHeartbeats 3000000 in
theorem tile_ok : ∀ x y z t : F, TwoIndependentStripReadings.cell x y z t = true →
    rainbow x y z t (tile x y z t) = true := by decide

theorem determined : ∀ x b c : F, apart x b c = true → c=0-x-b := by decide

theorem tile_back (x y z t : F) (u : Tile) (h : rainbow x y z t u = true) :
    TwoIndependentStripReadings.cell x y z t = true := by
  have test : ∀ x y z t a : F, rainbow x y z t (fill x z t a) = true →
      TwoIndependentStripReadings.cell x y z t = true := by decide
  obtain ⟨a,b,c,d⟩ := u
  have e := h
  simp only [rainbow,Bool.and_eq_true] at e
  have eb := determined _ _ _ e.1.2
  have ec := determined _ _ _ e.1.1.1
  have ed := determined _ _ _ e.2
  subst b c d
  exact test x y z t a h

def middle (u : Hop) : F :=
  let (x,_,_) := u
  let (i,_,_,p,_) := col u
  x.1 + i + p - (next u).1

def lower (u : Hop) : Tile :=
  let (i,_,_,p,_) := col u
  (u.1.1 + i,p,(next u).1,middle u)

def upper (u : Hop) : Tile :=
  let (_,j,d,_,q) := col u
  (u.1.2 + j,middle u + d,(next u).2,q)

def sound (t : Tile) := TwoIndependentStripReadings.cell t.1 t.2.1 t.2.2.1 t.2.2.2
def fitted (t : Tile) := tile t.1 t.2.1 t.2.2.1 t.2.2.2

theorem legal_hop (u : Hop) (h : next u ∈ transfer u.1 (col u)) :
    sound (lower u) = true ∧ sound (upper u) = true := by
  obtain ⟨⟨x,y⟩,⟨i,j,d,p,q⟩,v⟩ := u
  simp only [next,col,transfer,List.mem_filterMap] at h
  obtain ⟨b,_,e⟩ := h
  split at e
  · next c =>
    rw [Option.some.injEq] at e
    subst v
    exact Bool.and_eq_true_iff.mp c
  · contradiction

#print axioms tile_ok
#print axioms tile_back
end SafeFind.Print
