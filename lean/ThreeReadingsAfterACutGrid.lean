import Std

namespace CutGrid

abbrev F := Fin 3

def cell (x y z t : F) : Prop :=
  x+y = z+t ∧ (x=y ∨ z=t)

instance decidableCell (x y z t : F) : Decidable (cell x y z t) := by
  unfold cell
  infer_instance

-- Distinct representatives in each step suffice for every sum.
theorem twoChoices : ∀ a b c d s : F, a ≠ b → c ≠ d →
    a+c=s ∨ a+d=s ∨ b+c=s ∨ b+d=s := by decide +kernel

-- A pair of exceptional values on one diagonal, constant elsewhere.
theorem constantReturn : ∀ p q : F,
    let h := 0-p-q
    cell p q h h ∧ cell h h p q ∧ cell h h h h := by decide +kernel

def openCell (a b y d : F) : Prop :=
  let c := b+y-a
  let p := c+d
  let q := 1+a-d
  cell 1 a q d ∧ cell b y a c ∧ cell c d p 0 ∧ cell (0-p-q) (0-p-q) (1+y) b

instance decidableOpen (a b y d : F) : Decidable (openCell a b y d) := by
  unfold openCell
  infer_instance

-- Query the two opening values or the return.
def reading (i a b y d : F) : F :=
  let p := b+y-a+d
  let q := 1+a-d
  if i = 0 then p else if i = 1 then q else 0-p-q

def witness (i x : F) : F × F × F × F :=
  if i = 0 then
    if x = 0 then (1,0,0,1) else if x = 1 then (1,0,0,2) else (1,2,0,1)
  else if i = 1 then
    if x = 0 then (1,0,0,2) else if x = 1 then (1,0,0,1) else (0,1,1,2)
  else
    if x = 0 then (1,2,0,1) else if x = 1 then (0,2,2,2) else (1,0,0,1)

theorem anyOne : ∀ i x : F,
    let (a,b,y,d) := witness i x
    openCell a b y d ∧ reading i a b y d = x := by decide +kernel

theorem joint : ∀ b y d : F, openCell 2 b y d → reading 0 2 b y d = 0 := by
  decide +kernel

#print axioms twoChoices
#print axioms constantReturn
#print axioms anyOne
#print axioms joint

end CutGrid
