import Std.Tactic

/-! Duality for topologically ordered De Morgan circuits with shared, named wires. -/
namespace MatchingHalfCliqueDual

inductive Gate where
  | const (b : Bool)
  | inv (i : Nat)
  | meet (i j : Nat)
  | join (i j : Nat)

def Gate.dual : Gate → Gate
  | .const b => .const (!b)
  | .inv i => .inv i
  | .meet i j => .join i j
  | .join i j => .meet i j

def Gate.read (v : Nat → Bool) : Gate → Bool
  | .const b => b
  | .inv i => !(v i)
  | .meet i j => v i && v j
  | .join i j => v i || v j

def Gate.inversions : Gate → Nat
  | .inv _ => 1
  | _ => 0

def install (v : Nat → Bool) (wire : Nat) (b : Bool) (i : Nat) : Bool :=
  if i = wire then b else v i

def run (wire : Nat) (v : Nat → Bool) : List Gate → Nat → Bool
  | [] => v
  | g :: rest => run (wire+1) (install v wire (g.read v)) rest

theorem gate_dual (g : Gate) (v : Nat → Bool) :
    g.dual.read (fun i => !(v i)) = !(g.read v) := by
  cases g with
  | const b => rfl
  | inv i => rfl
  | meet i j => cases a : v i <;> cases b : v j <;> simp [Gate.dual, Gate.read, a, b]
  | join i j => cases a : v i <;> cases b : v j <;> simp [Gate.dual, Gate.read, a, b]

theorem circuit_dual (gates : List Gate) (wire : Nat) (v : Nat → Bool) (out : Nat) :
    run wire (fun i => !(v i)) (gates.map Gate.dual) out = !(run wire v gates out) := by
  induction gates generalizing wire v with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.map_cons, run, gate_dual]
    have update : install (fun i => !(v i)) wire (!(g.read v)) =
        fun i => !(install v wire (g.read v) i) := by
      funext i
      by_cases h : i = wire <;> simp [install, h]
    rw [update]
    exact ih (wire+1) (install v wire (g.read v))

theorem cost_dual (gates : List Gate) :
    (gates.map Gate.dual).length = gates.length ∧
    ((gates.map Gate.dual).map Gate.inversions).sum = (gates.map Gate.inversions).sum := by
  constructor
  · simp
  · induction gates with
    | nil => rfl
    | cons g rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      cases g <;> rfl

#print axioms circuit_dual
#print axioms cost_dual

end MatchingHalfCliqueDual
