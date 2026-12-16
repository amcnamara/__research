import SafeFindSquare

/-! Thirteen clauses per edge group, plus one positive rare row
per colour at each vertex. The signed word uses the all-majority
choice whenever the rare bit is zero. -/
namespace SafeFind.Print
open TwoIndependentStripReadings

abbrev Code := Bool × Bool × Bool

def modes (a : Code) :=
  (!a.1 || !a.2.1 || a.2.2) &&
  (!a.1 || a.2.1 || !a.2.2) &&
  (!a.1 || !a.2.1 || !a.2.2)

def link (a b : Code) := a.2.1 || a.2.2 || b.2.1

def ok13 (a b c : Code) :=
  modes a && modes b && modes c && link a b && link b c && link c a &&
    (a.2.2 || b.2.2 || c.2.2)

def few (z : Code) := !(z.1 && z.2.1 || z.2.1 && z.2.2 || z.2.2 && z.1)

def unit (x : F) : Code := (x == 0,x == 1,x == 2)
def atLeast (x y z : Code) :=
  (x.1 || y.1 || z.1) && (x.2.1 || y.2.1 || z.2.1) && (x.2.2 || y.2.2 || z.2.2)

def option (present : Bool) : Word := [present,!present,!present]
def group (x : F) := option (x==0) ++ option (x==1) ++ option (x==2)
def part (w : Word) (i : ℕ) : Code := (bit w i,bit w (i+1),bit w (i+2))

def passes (w : Word) := ok13 (part w 0) (part w 3) (part w 6)
def rare (w : Word) : Code := (bit w 0,bit w 3,bit w 6)
def signal (w : Word) (x : F) := bit w (3*x.val)

theorem lone : ∀ a b c : Code, ok13 a b c = true → few (a.1,b.1,c.1) = true := by
  simp only [Code,Prod.forall]
  decide
theorem owner (w : Word) (h : passes w = true) : few (rare w) = true := lone _ _ _ h

theorem exact_one : ∀ x y z : Code, few x = true → few y = true → few z = true →
    atLeast x y z = true → ∃ u v w : F, x=unit u ∧ y=unit v ∧ z=unit w ∧ apart u v w = true :=
  by
    simp only [Code,Prod.forall]
    decide

theorem each_group : ∀ x : F, (group x).length=9 ∧ passes (group x)=true ∧ rare (group x)=unit x :=
  by decide
theorem all_signals : ∀ x y : F, signal (group x) y = true ↔ x=y := by decide
theorem all_three : ∀ x y z : F,
    atLeast (unit x) (unit y) (unit z) = apart x y z := by decide

/-- Six consecutive groups at a site, in order long, short, 00, 01, 10, 11. -/
def colours (v : Tile) : List F :=
  let h := fitted v
  [v.2.2.1,v.2.2.2+2,h.1,h.2.1,h.2.2.1,h.2.2.2]

def atSite (v : Tile) : Word := (colours v).flatMap group

def encoded (u : Hop) : Word := atSite (lower u) ++ atSite (upper u)

def goodSite (v : Tile) :=
  let (x,y,z,t) := v
  let (a,b,c,d) := fitted v
  atLeast (unit x) (unit (a+1)) (unit c) &&
  atLeast (unit (y+1)) (unit b) (unit d) &&
  atLeast (unit z) (unit a) (unit b) &&
  atLeast (unit (t+2)) (unit c) (unit d)

theorem site_ok (v : Tile) (h : sound v = true) :
    goodSite v = true ∧ ∀ x ∈ colours v, passes (group x)=true := by
  constructor
  · rcases v with ⟨x,y,z,t⟩
    simp only [goodSite,all_three]
    exact tile_ok _ _ _ _ h
  · exact fun x _ => (each_group x).2.1

@[simp] theorem atSite_size (v : Tile) : (atSite v).length = 54 := by
  have h (x : F) := (each_group x).1
  simp [atSite,colours,h]

@[simp] theorem encoded_size (u : Hop) : (encoded u).length = 108 := by
  rw [encoded,List.length_append,atSite_size,atSite_size]

def toWord (l : Trail) := l.flatMap encoded

@[simp] theorem word_length (l : Trail) : (toWord l).length = 108*l.length := by
  simp only [toWord,List.length_flatMap,encoded_size,List.map_const',List.sum_replicate]
  exact Nat.mul_comm _ _

theorem read_lower (u : Hop) (v : F) :
    bit (encoded u) (9+3*v.val) = true ↔ middle u+2=v := by
  let y := lower u
  let f := fitted y
  have e : encoded u = group y.2.2.1 ++ (group (middle u+2) ++
      (group f.1 ++ (group f.2.1 ++ (group f.2.2.1 ++ (group f.2.2.2 ++ atSite (upper u)))))) := by
    simp [encoded,atSite,colours,y,f,lower]
  rw [e]
  rw [bit,List.getD_eq_getElem?_getD,List.getElem?_append_right
    (show (group y.2.2.1).length ≤ 9+3*v.val by rw [(each_group _).1]; omega),
    (each_group _).1,Nat.add_sub_cancel_left,List.getElem?_append_left
    (show 3*v.val < (group (middle u+2)).length by rw [(each_group _).1]; omega)]
  exact all_signals _ _

#print axioms exact_one
#print axioms read_lower
end SafeFind.Print
