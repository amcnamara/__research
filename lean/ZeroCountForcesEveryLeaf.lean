import Init

/- A printed adder at a zero count. Check a formal algebraic identity
   without identifying x^2 with x. A monomial is a multiset encoded as
   a sorted list of indices. Checked terms include both field rows. -/
namespace ZeroCountForcesEveryLeaf

abbrev Term := List Nat
abbrev Poly := List Term

def insertT (i : Nat) : Term → Term
  | [] => [i]
  | j :: xs => if i ≤ j then i :: j :: xs else j :: insertT i xs

def mul (p q : Poly) : Poly :=
  p.flatMap (fun a => q.map (fun b => (a ++ b).foldr insertT []))

def toggle (p : Poly) (x : Term) : Poly :=
  if p.contains x then p.erase x else x :: p

def products : List Poly :=
  let x : Poly := [[0]]
  let xy : Poly := [[0,1]]
  let s : Poly := [[3]]
  let h : Poly := [[4]]
  [mul (s ++ [[0],[1],[2]]) (x ++ xy),
   mul s (x ++ xy),
   mul (h ++ [[0,1],[0,2],[1,2]]) x,
   mul h x,
   mul [[0],[0,0]] [[],[2]],
   mul [[1],[1,1]] x]

theorem cubic : products.flatten.foldl toggle [] = [[0]] ∧
    products.flatten.all (fun u => u.length ≤ 3) = true := by decide

abbrev Col := Bool × Bool

def carry (a b c : Bool) := (a && b) ^^ ((a ^^ b) && c)

def zeroWord : List Col → Bool → Prop
  | [], c => c = false
  | (x,y) :: tail, c => (x ^^ y ^^ c) = false ∧ zeroWord tail (carry x y c)

theorem undo (xs : List Col) (c : Bool) (hyp : zeroWord xs c) :
    c = false ∧ xs = List.replicate xs.length (false,false) := by
  induction xs generalizing c with
  | nil => exact ⟨hyp,rfl⟩
  | cons head tail ih =>
    obtain ⟨x,y⟩ := head
    obtain ⟨s,r⟩ := hyp
    obtain ⟨h,e⟩ := ih _ r
    have claim : c = false ∧ (x,y) = (false,false) := by
      cases x <;> cases y <;> cases c <;> revert s h <;> decide
    refine ⟨claim.1, ?_⟩
    change (x,y) :: tail = (false,false) :: List.replicate tail.length (false,false)
    rw [claim.2]
    exact congrArg (List.cons (false,false)) e

theorem overflow : (true ^^ true ^^ false) = false ∧
    ¬ zeroWord [(true,true)] false := by
  simp [zeroWord,carry]

#print axioms cubic
#print axioms undo
#print axioms overflow
end ZeroCountForcesEveryLeaf
