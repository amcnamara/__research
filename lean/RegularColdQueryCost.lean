import Std.Tactic

namespace RegularColdQueryCost

def syndrome {Row Site : Type} (a : Row → Site → Bool) : List Row → Site → Bool
  | [], _ => false
  | e :: es, v => a e v != syndrome a es v

theorem untouched {Row Site : Type} (a : Row → Site → Bool) (es : List Row) (v : Site)
    (avoid : ∀ e ∈ es, a e v = false) : syndrome a es v = false := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have first := avoid e (by simp)
    have tail := ih (by intro f hf; exact avoid f (by simp [hf]))
    simp [syndrome, first, tail]

/-- The selected physical coordinates distinguish zero on the true images of
surrogate dependencies. All rows touching any selected coordinate were deleted. -/
theorem sparsePuncture {Row Site Chart : Type} (a : Row → Site → Bool)
    (b : Row → Chart → Bool) (sites : List Site)
    (separates : ∀ xs, (∀ q, syndrome b xs q = false) →
      (∀ v ∈ sites, syndrome a xs v = false) → ∀ v, syndrome a xs v = false)
    (xs : List Row) (dep : ∀ q, syndrome b xs q = false)
    (avoid : ∀ e ∈ xs, ∀ v ∈ sites, a e v = false) :
    ∀ v, syndrome a xs v = false := by
  apply separates xs dep
  intro v hv
  exact untouched a xs v (by intro e he; exact avoid e he v hv)

theorem incidentCost {Row : Type} (cap : Nat) (incident : List (List Row))
    (degree : ∀ es ∈ incident, es.length ≤ cap) :
    incident.flatten.length ≤ incident.length*cap := by
  induction incident with
  | nil => simp
  | cons es rest ih =>
    have head := degree es (by simp)
    have tail := ih (by intro ys hy; exact degree ys (by simp [hy]))
    simp [Nat.add_mul] at *
    omega

def weight : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + weight bs

def xorWord : List Bool → List Bool → List Bool
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x != y) :: xorWord xs ys

def combine : List (List Bool) → List Bool
  | [] => []
  | x :: xs => xorWord x (combine xs)

def load (xs : List (List Bool)) : Nat := (xs.map weight).sum

theorem xorWeight (xs ys : List Bool) :
    weight (xorWord xs ys) ≤ weight xs + weight ys := by
  induction xs generalizing ys with
  | nil => simp [xorWord, weight]
  | cons x xs ih =>
    cases ys with
    | nil => simp [xorWord, weight]
    | cons y ys =>
      have h := ih ys
      cases x <;> cases y <;> simp [xorWord, weight] at * <;> omega

theorem combinedWeight (xs : List (List Bool)) : weight (combine xs) ≤ load xs := by
  induction xs with
  | nil => simp [weight, combine, load]
  | cons x xs ih =>
    have h := xorWeight x (combine xs)
    simp [combine, load] at *
    omega

theorem sublistLoad {xs ys : List (List Bool)} (sub : xs.Sublist ys) :
    load xs ≤ load ys := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons b h ih => simp [load] at *; omega
  | cons₂ b h ih => simp [load] at *; omega

/-- The selected nonzero true dependencies in disjoint groups of surrogate basis
words charge their minimum weight against the total length of the groups. -/
theorem groupLoad (d : Nat) (blocks : List (List (List Bool)))
    (witness : ∀ b ∈ blocks, ∃ choice, choice.Sublist b ∧ d ≤ weight (combine choice)) :
    blocks.length*d ≤ (blocks.map load).sum := by
  induction blocks with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨choice, sub, bound⟩ := witness b (by simp)
    have hb := Nat.le_trans bound (Nat.le_trans (combinedWeight choice) (sublistLoad sub))
    have tail := ih (by intro a ha; exact witness a (by simp [ha]))
    simp [Nat.add_mul] at *
    omega

/-- A rank-L change loses at most L dimensions and puts one true dependency in
each full group of L+1 surrogate basis vectors. The last group costs at most L. -/
theorem rankCost (k surrogate deleted change distance total : Nat)
    (rankChange : k ≤ deleted + change + surrogate)
    (packing : surrogate / (change+1) * distance ≤ total) :
    k*distance ≤ (deleted+2*change)*distance + (change+1)*total := by
  have rem : surrogate % (change+1) < change+1 := Nat.mod_lt _ (by omega)
  have eq := Nat.mod_add_div surrogate (change+1)
  have size : k ≤ (deleted+2*change) + (change+1)*(surrogate/(change+1)) := by omega
  calc
    k*distance ≤ ((deleted+2*change) + (change+1)*(surrogate/(change+1)))*distance :=
      Nat.mul_le_mul_right _ size
    _ = (deleted+2*change)*distance + (change+1)*(surrogate/(change+1)*distance) := by
      simp [Nat.add_mul, Nat.mul_assoc]
    _ ≤ (deleted+2*change)*distance + (change+1)*total :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ packing) _

#print axioms groupLoad
#print axioms rankCost
#print axioms sparsePuncture
#print axioms incidentCost

end RegularColdQueryCost
