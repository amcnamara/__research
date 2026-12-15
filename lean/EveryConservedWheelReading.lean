import Std

namespace ConservedWheel

abbrev F := Fin 3
abbrev W := Fin 12 → F

def localRow (x y z t : F) : Prop := x+y=z+t ∧ (x=y ∨ z=t)
instance (x y z t : F) : Decidable (localRow x y z t) := by
  unfold localRow; infer_instance

def legal (w : W) : Prop :=
  localRow (w 7) (w 4) (w 2) (w 3) ∧
  localRow (w 1) (w 10) (w 4) (w 5) ∧
  localRow (w 11) (w 8) (w 6) (w 7) ∧
  localRow (w 0) (w 5) (w 8) (w 9) ∧
  localRow (w 3) (w 9) (w 10) (w 11)
instance (w : W) : Decidable (legal w) := by unfold legal; infer_instance

def route (p q : F) : W :=
  if p=0 then
    if q=0 then List.get [0,0,0,1,2,2,0,2,1,1,1,1]
    else List.get [0,0,0-q,0-q,0,0,q,q,q,0-q,0,q]
  else if q=0 then List.get [p,0-p,0,0-p,p,0,0,p,0-p,0-p,0-p,0-p]
  else if p=q then List.get [p,0-p,0-p,0,p,p,p,p,0-p,0,0,0]
  else List.get [p,0-p,p,0,0-p,0-p,0-p,0-p,0,0,0-p,p]

def lift (a b c : F) : W :=
  let m := 0-a-b
  fun i => m+route (a-m) (c-m) i

set_option maxHeartbeats 2000000

theorem full : ∀ a b c d : F, a+b=c+d →
    let w := lift a b c
    legal w ∧ w 0=a ∧ w 1=b ∧ w 6=c ∧ w 2=d := by
  decide +kernel

theorem inside : ∀ j : Fin 12, j≠0 → j≠1 → j≠2 → j≠6 →
    ∀ t : F, let w := fun i => t * route 0 0 j * route 0 0 i
    legal w ∧ w 0=0 ∧ w 1=0 ∧ w 6=0 ∧ w 2=0 ∧ w j=t := by
  decide +kernel

#print axioms full
#print axioms inside
end ConservedWheel
