import MatchingHalfCliqueDual

/- Partial Boolean certificates have a true rail and a false rail. Both
   can be zero. Soundness is with respect to one common Boolean completion. -/
namespace TotalMatchingRailSoundness
open MatchingHalfCliqueDual

abbrev Pair := Bool × Bool

def compatible (p : Pair) (b : Bool) : Prop :=
  (p.1 = true → b = true) ∧ (p.2 = true → b = false)

def andPair (p q : Pair) : Pair := (p.1 && q.1, p.2 || q.2)
def orPair (p q : Pair) : Pair := (p.1 || q.1, p.2 && q.2)

private theorem and_ok (p q : Pair) (x y : Bool) :
    compatible p x → compatible q y → compatible (andPair p q) (x && y) := by
  rcases p with ⟨p0,p1⟩; rcases q with ⟨q0,q1⟩
  cases x <;> cases y <;> simp_all [compatible,andPair]

private theorem or_ok (p q : Pair) (x y : Bool) :
    compatible p x → compatible q y → compatible (orPair p q) (x || y) := by
  rcases p with ⟨p0,p1⟩; rcases q with ⟨q0,q1⟩
  cases x <;> cases y <;> simp_all [compatible,orPair]

def readPair (p : Nat → Pair) : Gate → Pair
  | .const b => (b,!b)
  | .inv i => ((p i).2,(p i).1)
  | .meet i j => andPair (p i) (p j)
  | .join i j => orPair (p i) (p j)

theorem read_compatible (g : Gate) (p : Nat → Pair) (v : Nat → Bool)
    (h : ∀ i, compatible (p i) (v i)) : compatible (readPair p g) (g.read v) := by
  cases g with
  | const b => cases b <;> simp [compatible,readPair,Gate.read]
  | inv i => have hh := h i; cases hi : v i <;> simp_all [compatible,readPair,Gate.read]
  | meet i j => exact and_ok _ _ _ _ (h i) (h j)
  | join i j => exact or_ok _ _ _ _ (h i) (h j)

def installPair (p : Nat → Pair) (wire : Nat) (a : Pair) (i : Nat) :=
  if i = wire then a else p i

def runPair (wire : Nat) (p : Nat → Pair) : List Gate → Nat → Pair
  | [] => p
  | g :: gs => runPair (wire+1) (installPair p wire (readPair p g)) gs

theorem common_completion (gs : List Gate) (wire : Nat) (p : Nat → Pair) (v : Nat → Bool)
    (h : ∀ i, compatible (p i) (v i)) :
    ∀ i, compatible (runPair wire p gs i) (run wire v gs i) := by
  induction gs generalizing wire p v with
  | nil => exact h
  | cons g gs ih =>
    apply ih (wire+1)
    intro i
    by_cases hi : i = wire
    · simp only [installPair,install,hi,ite_true]
      exact read_compatible g p v h
    · simpa only [installPair,install,hi,ite_false] using h i

theorem minimal_completion (p : Pair) (disjoint : ¬ (p.1 = true ∧ p.2 = true)) :
    compatible p p.1 := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> simp_all [compatible]

#print axioms common_completion
#print axioms minimal_completion
end TotalMatchingRailSoundness
