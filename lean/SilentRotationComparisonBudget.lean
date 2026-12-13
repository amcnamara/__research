import Std

/-!
Moving an available outgoing arc slot to a neighbor on an induced graph.
All scalar comparisons at the end are integer identities or inequalities
after clearing denominators of the explicit 73-copy threshold map.
-/
namespace SilentRotationComparisonBudget

variable {V : Type} [DecidableEq V]

inductive Walk : V → List (V × V) → V → Prop where
  | stop (x) : Walk x [] x
  | edge (x y z) (es) : Walk y es z → Walk x ((x,y)::es) z

def hit (u v : V) : Nat := if u = v then 1 else 0

def outAt (v : V) : List (V × V) → Nat
  | [] => 0
  | e::es => hit e.1 v + outAt v es

def turn (es : List (V × V)) : List (V × V) := es.map Prod.swap

theorem degrees {x y : V} {es : List (V × V)} (path : Walk x es y)
    (v : V) (rest : List (V × V)) :
    outAt v (es ++ rest) + hit y v =
      outAt v (turn es ++ rest) + hit x v := by
  induction path with
  | stop => rfl
  | edge a b c arcs _ ih =>
    change hit a v + outAt v (arcs ++ rest) + hit c v =
      hit b v + outAt v (turn arcs ++ rest) + hit a v
    omega

/-- The next arc y → w disappeared on deleting w. This includes the
    zero-length prefix. Both the root slot and all other caps are checked. -/
theorem exposed {x y : V} {es : List (V × V)} (path : Walk x es y)
    (w : V) (rest : List (V × V))
    (before : ∀ v, outAt v (es ++ (y,w)::rest) ≤ 2) :
    outAt x (turn es ++ rest) < 2 ∧ ∀ v, outAt v (turn es ++ rest) ≤ 2 := by
  have add : ∀ rs : List (V × V), ∀ v,
      outAt v (rs ++ (y,w)::rest) = outAt v (rs ++ rest) + hit y v := by
    intro rs v
    induction rs with
    | nil => simp [outAt, Nat.add_comm]
    | cons e rs ih => simp only [List.cons_append, outAt, ih]; omega
  have bound (v : V) : outAt v (turn es ++ rest) + hit x v ≤ 2 := by
    rw [← degrees path v rest, ← add es v]
    exact before v
  constructor
  · have h := bound x
    simp only [hit, if_true] at h
    omega
  · intro v
    have h := bound v
    omega

/-- Integer telescoping for the vacancies Z(next)/Z(current). -/
def ratios (s : Nat) : List Nat → Nat × Nat
  | [] => (1,1)
  | t :: rest => (t*(ratios t rest).1, s*(ratios t rest).2)

def endpoint (s : Nat) : List Nat → Nat
  | [] => s
  | t :: rest => endpoint t rest

theorem telescope (s : Nat) (xs : List Nat) :
    s*(ratios s xs).1 = endpoint s xs * (ratios s xs).2 := by
  induction xs generalizing s with
  | nil => rfl
  | cons t xs ih =>
    rw [endpoint, ratios]
    change s*(t*(ratios t xs).1) = endpoint t xs * (s*(ratios t xs).2)
    rw [ih t, Nat.mul_left_comm]

def a : Nat := 24^73
def b : Nat := 23^74
def numerator (grid i : Nat) := a * (grid-i)^73
def denominator (grid i : Nat) := b*grid^73 + numerator grid i

theorem field : a ≤ b ∧ 24*numerator 24 1 = denominator 24 1 ∧ 73 < 3^4 := by decide

/-- Use the smallest numerator and largest denominator of |f'| on
    [1247/30000,1253/30000]. -/
theorem slope :
    73*a*(30000-1253)^72*b*30000^74 > 3*(denominator 30000 1247)^2 := by decide

def grid := 100000000
def step (l h L H : Nat) : Bool :=
  decide (grid*numerator grid h ≤ L*denominator grid h ∧
          H*denominator grid l ≤ grid*numerator grid l ∧ L < l ∧ h < H)

theorem eight :
    1247*grid ≤ 4156667*30000 ∧ 4176666*30000 ≤ 1253*grid ∧
    (step 4156667 4176666 4136357 4197187 &&
     step 4136357 4197187 4074803 4259825 &&
     step 4074803 4259825 3892219 4455079 &&
     step 3892219 4455079 3371486 5084764 &&
     step 3371486 5084764 2107812 7362645 &&
     step 2107812 7362645 364221 17025895 &&
     step 364221 17025895 118 42677800 &&
     step 118 42677800 1 49281836) = true := by decide

def bank (n d : Nat) := (d^12 + (d-n)^12)^4
def total (n d : Nat) := bank n d + 2*d^48

/-- The quarter-error allowance, one thousandth of tail and 1/50 for
    sampling add to 271/1000 on either side of the 11/18 threshold. -/
theorem terminal :
    18000*bank 1 10000000 > (11000+18*271)*total 1 10000000 ∧
    18000*bank 49 100 < (11000-18*271)*total 49 100 := by decide

#print axioms degrees
#print axioms exposed
#print axioms telescope
#print axioms field
#print axioms slope
#print axioms eight
#print axioms terminal
end SilentRotationComparisonBudget
