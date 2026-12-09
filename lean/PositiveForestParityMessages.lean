import Std.Tactic

/- The two rails represent possible values on an edge. All operations on
   rails in the actual messages are AND, OR, constants, or a wire exchange. -/
namespace PositiveForestParityMessages

abbrev Rails := Bool × Bool

def exact (x : Bool) : Rails := (!x,x)
def allowed (a : Rails) (x : Bool) : Bool := if x then a.2 else a.1

def combine (a b : Rails) : Rails :=
  ((a.1 && b.1) || (a.2 && b.2), (a.1 && b.2) || (a.2 && b.1))

def outgoing (edge : Bool) (others : Rails) : Rails := (others.2, edge && others.1)

theorem combine_exact (a b : Bool) : combine (exact a) (exact b) = exact (xor a b) := by
  cases a <;> cases b <;> decide

theorem combine_sound (a b : Rails) (x y : Bool)
    (ax : allowed a x = true) (by' : allowed b y = true) :
    allowed (combine a b) (xor x y) = true := by
  rcases a with ⟨a0,a1⟩
  rcases b with ⟨b0,b1⟩
  cases x <;> cases y <;> simp_all [allowed,combine]

theorem send_sound (edge : Bool) (others : Rails) (x : Bool)
    (inDomain : x = true → edge = true) (agrees : allowed others (!x) = true) :
    allowed (outgoing edge others) x = true := by
  cases x <;> simp_all [allowed,outgoing]

theorem absent_neutral (others : Rails) (solution : allowed others true = true) :
    outgoing false others = exact false := by
  simp_all [allowed,outgoing,exact]

theorem skip_absent (a : Rails) : combine a (exact false) = a := by
  rcases a with ⟨a0,a1⟩
  simp [combine,exact]

def oddSize (n : Nat) : Bool := decide (n % 2 = 1)

theorem odd_add (a b : Nat) : oddSize (a+b) = xor (oddSize a) (oddSize b) := by
  by_cases ha : a%2=1 <;> by_cases hb : b%2=1 <;>
    simp [oddSize,ha,hb] <;> omega

theorem send_exact (x : Bool) : outgoing true (exact x) = exact (!x) := by
  cases x <;> decide

mutual
  inductive Tree where
    | vertex : Children → Tree
  inductive Children where
    | none : Children
    | cons : Tree → Children → Children
end

mutual
  def treeSize : Tree → Nat
    | .vertex xs => 1 + childrenSize xs
  def childrenSize : Children → Nat
    | .none => 0
    | .cons t xs => treeSize t + childrenSize xs
end

mutual
  def treeRead : Tree → Rails
    | .vertex xs => outgoing true (childrenRead xs)
  def childrenRead : Children → Rails
    | .none => exact false
    | .cons t xs => combine (treeRead t) (childrenRead xs)
end

mutual
  theorem tree_exact : ∀ t, treeRead t = exact (oddSize (treeSize t))
    | .vertex xs => by
      rw [treeRead,children_exact xs,send_exact,treeSize,odd_add]
      cases oddSize (childrenSize xs) <;> decide +revert
  theorem children_exact : ∀ xs, childrenRead xs = exact (oddSize (childrenSize xs))
    | .none => rfl
    | .cons t xs => by
      rw [childrenRead,tree_exact t,children_exact xs,combine_exact,childrenSize,odd_add]
end

#print axioms combine_sound
#print axioms send_sound
#print axioms absent_neutral
#print axioms tree_exact
end PositiveForestParityMessages
