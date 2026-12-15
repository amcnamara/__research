import Std

/- The local sign convention is zero for agreement along an edge.
A vertex always changes bit. Pair a step with the next one to price
a circle, or all but the final edge of the path. -/
namespace OpenPath

abbrev Segment := Bool × Bool

def walk (x : Bool) : List Segment → Bool
  | [] => x
  | (a,b)::r => walk (!((!(x ^^ a)) ^^ b)) r

def parity : List Bool → Bool
  | [] => false
  | a::r => a ^^ parity r

def mark (r : List Segment) : Bool :=
  parity (r.map Prod.fst) ^^ parity (r.map Prod.snd)

theorem arrive (r : List Segment) (x : Bool) : walk x r = (x ^^ mark r) := by
  induction r generalizing x with
  | nil => cases x <;> rfl
  | cons a r ih =>
    rcases a with ⟨b,c⟩
    rw [walk, ih]
    simp only [mark,List.map_cons,parity]
    cases x <;> cases b <;> cases c <;> cases parity (r.map Prod.fst) <;>
      cases parity (r.map Prod.snd) <;> rfl

/-- Restoring one alternating class instead of its mate leaves the full
matching parity unchanged. The other edges contribute the common bit k. -/
def stable (r : List Segment) : Prop :=
  ∃ k : Bool, (k ^^ parity (r.map Prod.fst)) = (k ^^ parity (r.map Prod.snd))

theorem balanced (r : List Segment) (h : stable r) : mark r = false := by
  obtain ⟨k, h⟩ := h
  unfold mark
  generalize parity (r.map Prod.fst) = a at *
  generalize parity (r.map Prod.snd) = b at *
  cases k <;> cases a <;> cases b <;> first | rfl | contradiction

theorem circles (R : List (List Segment)) (h : ∀ r ∈ R, stable r) :
    parity (R.map mark) = false := by
  induction R with
  | nil => rfl
  | cons a R ih =>
    have h' : ∀ r ∈ R, stable r := fun r hr => h r (List.mem_cons_of_mem a hr)
    rw [List.map_cons, parity, balanced a (h a (by simp)), ih h']
    rfl

/-- Signed bits x,y on the two fixed half-edges. Enter the regular path
at !x and leave it with !y after the last sign t. -/
theorem closePath (R : List (List Segment)) (r : List Segment) (x y t : Bool)
    (h : ∀ s ∈ R, stable s)
    (charge : ((mark r ^^ t) ^^ parity (R.map mark)) = (x ^^ y)) :
    (walk (!x) r ^^ t) = !y := by
  rw [circles R h, Bool.xor_false] at charge
  rw [arrive, Bool.xor_assoc, charge]
  cases x <;> cases y <;> rfl

#print axioms OpenPath.arrive
#print axioms OpenPath.closePath
end OpenPath
