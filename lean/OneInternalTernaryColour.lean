import Std

namespace InternalColour

abbrev F := Fin 3

def port (h p q : F) : Fin 4 → F :=
  List.get [h+p,h-p,h+q,h-q]

def inside (h p q : F) : Fin 4 → F :=
  let a := h+1+p+q+q*q-p*p
  let b := 0-(h+q)-a
  List.get [a,b,0-(h+p)-a-1,0-(h-p)-1-b]

def proper (x y z : F) : Prop := x+y+z=0 ∧ x≠y
instance (x y z : F) : Decidable (proper x y z) := by unfold proper; infer_instance

/-- The recovered orientation puts shifts one and two on ports one and three. -/
theorem square : ∀ h p q : F, p*q=0 →
    let u := inside h p q
    proper (u 0 + 1) (u 2) (h+p) ∧ proper (u 1) (u 3) (h-p+1) ∧
    proper (u 0) (u 1) (h+q) ∧ proper (u 2) (u 3) (h-q+2) := by
  decide +kernel

theorem common : ∀ h p q a : F, ∀ e : Fin 4,
    inside (h+a) p q e=inside h p q e+a := by
  decide +kernel

def size (a b c d e : F) : Nat :=
   ([a,b,c,d,e].eraseDups).length

def countLocal (i j e : Fin 4) : Nat :=
   let f := fun p q : F => inside (port 0 p q i + port 0 p q j) p q e
   size (f 0 0) (f 1 0) (f 2 0) (f 0 1) (f 0 2)

theorem sizes : ∀ i j : Fin 4, i<j →
    let w := [countLocal i j 0, countLocal i j 1, countLocal i j 2, countLocal i j 3]
    (w.all (fun n => n==2 || n==3)) = true ∧
    w.count 2 = (if i.val/2=j.val/2 then 0 else 2) := by
  decide +kernel

/-- A single changing local difference never supplies three colours. -/
theorem line : ∀ a b c : F, c≠0 →
    [a,a+b+c,a-b+c].eraseDups.length=2 := by
  decide +kernel

#print axioms square
#print axioms common
#print axioms sizes
#print axioms line

end InternalColour
