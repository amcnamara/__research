import Std

namespace TernaryRuns

abbrev F := Fin 3

def val (a : Bool) : F := if a then 2 else 1

def ending (a single rev : Bool) : F × F :=
  if single then (if rev then (0,val a) else (val a,0))
  else (val a,val a)

def legal (p q : F × F) : Prop :=
  p.1+p.2=q.1+q.2 ∧ (p.1=p.2 ∨ q.1=q.2)

instance (p q : F × F) : Decidable (legal p q) := by
  unfold legal
  infer_instance

set_option maxHeartbeats 3000000

theorem turn : ∀ a b : F, legal (a,b) (0,0) ↔ b = 0-a := by decide

theorem equalWhenBoth : ∀ a b c d : F, legal (a,b) (c,d) →
    (a ≠ 0 ∨ b ≠ 0) → (c ≠ 0 ∨ d ≠ 0) →
    (a ≠ 0 → b ≠ 0 → a=b) ∧ (c ≠ 0 → d ≠ 0 → c=d) := by decide

theorem chord : ∀ i j a b s t u v : Bool,
    legal (ending (i ^^ a) s u) (ending (j ^^ b) t v) ↔
    (s && t) = false ∧ (i ^^ j) = ((a ^^ b) ^^ (s || t)) := by decide

-- A letter contributes its parity to the gap exactly if one endpoint
-- is there. There are an even number of intervening visits.
theorem gap (inside outside crossing pairs : Nat)
    (count : inside = crossing+2*pairs)
    (even : (inside+outside)%2=0) : outside%2=crossing%2 := by omega

-- In the helical word the mate of the even starting visit lies
-- 2*n-(2*d-1) steps away. A single interval would repeat many letters.
theorem longInterval (n d len paired : Nat)
    (step : 4 ≤ d) (size : 4*d ≤ n)
    (far : 2*n+1 ≤ len+2*d)
    (repeatCount : len+1 ≤ n+paired) : 4 ≤ paired := by omega

#print axioms turn
#print axioms equalWhenBoth
#print axioms chord
#print axioms gap
#print axioms longInterval

end TernaryRuns
