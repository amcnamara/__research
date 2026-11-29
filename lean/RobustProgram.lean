import RobustGate

/-! The literal-to-gate program. Fresh wires are named by clause and position. -/
namespace RobustLift

structure Literal where
  site : Nat
  negative : Bool
deriving Repr, DecidableEq, Inhabited

abbrev Clause := Triple Literal
abbrev Formula (n : Nat) := Fin n → Clause
abbrev GateID (n : Nat) := Fin n × Fin 5

inductive Wire (n : Nat) where
  | zero
  | input (site : Nat)
  | negated (clause : Fin n) (slot : Fin 3)
  | both (clause : Fin n)
deriving Repr, DecidableEq, Inhabited

structure Gate (n : Nat) where
  x : Wire n
  y : Wire n
  z : Wire n
  inverted : Bool
deriving Repr, DecidableEq, Inhabited

def localLiteral (c : Clause) (j : Fin 3) :=
  match j.val with | 0 => c.1 | 1 => c.2.1 | _ => c.2.2

def falseWire (i : Fin n) (j : Fin 3) (l : Literal) : Wire n :=
  if l.negative then .input l.site else .negated i j

def negation (i : Fin n) (j : Fin 3) (l : Literal) : Gate n :=
  ⟨.input l.site,.input l.site,.negated i j,true⟩

def atGate (F : Formula n) (g : GateID n) : Gate n :=
  let i := g.1
  let c := F i
  match g.2.val with
  | 0 => negation i 0 c.1
  | 1 => negation i 1 c.2.1
  | 2 => negation i 2 c.2.2
  | 3 => ⟨falseWire i 0 c.1,falseWire i 1 c.2.1,.both i,false⟩
  | _ => ⟨.both i,falseWire i 2 c.2.2,.zero,false⟩

def nodes (c : Clause) : List (Fin 5) :=
  (if c.1.negative then [] else [0]) ++ (if c.2.1.negative then [] else [1]) ++
    (if c.2.2.negative then [] else [2]) ++ [3,4]

def gates (F : Formula n) : List (GateID n) :=
  (List.finRange n).flatMap fun i => (nodes (F i)).map (fun j => (i,j))

def signal (g : Gate n) (m : Fin 6) : Wire n :=
  match m.val with | 0 => .zero | 1 => g.x | 2 => .zero | 3 => g.y | _ => g.z

def gateLoss (g : Gate n) (v : Wire n → Bool) := (gateError (v g.x) (v g.y) (v g.z) g.inverted).toNat

def failedLit (x : Nat → Bool) (l : Literal) := !(x l.site ^^ l.negative)
def failed (x : Nat → Bool) (c : Clause) :=
  ((failedLit x c.1 && failedLit x c.2.1) && failedLit x c.2.2).toNat
def oldLoss (F : Formula n) (x : Nat → Bool) := total (fun i => failed x (F i)) (List.finRange n)

def propagate (F : Formula n) (x : Nat → Bool) : Wire n → Bool
  | .zero => false
  | .input i => x i
  | .negated i j => !(x (localLiteral (F i) j).site)
  | .both i => failedLit x (F i).1 && failedLit x (F i).2.1

private def localCost (a b c x y z h k l u : Bool) :=
  (if a then 0 else (gateError x x h true).toNat) +
  (if b then 0 else (gateError y y k true).toNat) +
  (if c then 0 else (gateError z z l true).toNat) +
  (gateError (if a then x else h) (if b then y else k) u false).toNat +
  (gateError u (if c then z else l) false false).toNat

private theorem clause_table : ∀ a b c x y z h k l u : Bool,
    ((!(x ^^ a) && !(y ^^ b)) && !(z ^^ c)).toNat ≤ localCost a b c x y z h k l u := by decide

private theorem encode_table : ∀ a b c x y z : Bool,
    localCost a b c x y z (!x) (!y) (!z) (!(x ^^ a) && !(y ^^ b)) =
      ((!(x ^^ a) && !(y ^^ b)) && !(z ^^ c)).toNat := by decide

private theorem program_cost (F : Formula n) (i : Fin n) (v : Wire n → Bool) (hz : v .zero=false) :
    let c := F i
    total (fun j => gateLoss (atGate F (i,j)) v) (nodes c) =
      localCost c.1.negative c.2.1.negative c.2.2.negative
      (v (.input c.1.site)) (v (.input c.2.1.site)) (v (.input c.2.2.site))
      (v (.negated i 0)) (v (.negated i 1)) (v (.negated i 2)) (v (.both i)) := by
  dsimp only
  cases a : (F i).1.negative <;> cases b : (F i).2.1.negative <;> cases c : (F i).2.2.negative <;>
    simp [nodes,a,b,c,atGate,negation,falseWire,gateLoss,total,localCost,hz,Nat.add_assoc]

theorem circuit_lower (F : Formula n) (v : Wire n → Bool) (hz : v .zero=false) :
    oldLoss F (fun i => v (.input i)) ≤ total (fun g => gateLoss (atGate F g) v) (gates F) := by
  rw [gates,total_flatMap]
  apply total_le; intro i _
  rw [total_map,program_cost F i v hz]
  exact clause_table _ _ _ _ _ _ _ _ _ _

theorem circuit_attain (F : Formula n) (x : Nat → Bool) :
    total (fun g => gateLoss (atGate F g) (propagate F x)) (gates F) = oldLoss F x := by
  rw [gates,total_flatMap]
  apply total_congr; intro i _
  rw [total_map,program_cost F i (propagate F x) rfl]
  exact encode_table _ _ _ _ _ _

end RobustLift
