import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Basic

/-!
The recovered handles are singletons, prefixes, and prefixes with one
position removed. Read the binary demand starting at the large end. Each
handle pays for at most one transition of the prefix stripe and at most one
error. The following greedy lower bound scores both, even at a tie.
-/
namespace PrefixHoles
def miss (a b : Bool) : ℕ := if a = b then 0 else 1

/-- A comparison stripe starts at c. Its fee counts both changes and errors. -/
inductive Fits : Bool → List Bool → ℕ → Prop
  | empty (c) : Fits c [] 0
  | step (x c b : Bool) {xs m} (h : Fits b xs m) :
      Fits c (x :: xs) (m + miss x b + miss c b)

/-- In the mismatch case consume the pair, with one error or one change. -/
inductive Greedy : Bool → List Bool → ℕ → Prop
  | nil (a) : Greedy a [] 0
  | one (a) : Greedy a [!a] 1
  | stay (a) {xs m} (h : Greedy a xs m) : Greedy a (a :: xs) m
  | pair (a x) {xs m} (h : Greedy x xs m) :
      Greedy a ((!a) :: x :: xs) (m+1)

private theorem terminal : ∀ a b c, 1 ≤ miss (!a) b + miss c b + miss a c := by
  decide

private theorem first : ∀ a b c, miss a b ≤ miss a b + miss c b + miss a c := by
  decide

private theorem nextPair : ∀ a b c x d,
    miss x d + 1 ≤ miss x d + miss b d + miss (!a) b + miss c b + miss a c := by
  decide

theorem minimal {a xs n} (g : Greedy a xs n) :
    ∀ {c t}, Fits c xs t → n ≤ t + miss a c := by
  induction g with
  | nil a => intro c t _; omega
  | one a =>
    intro c t p
    cases p with
    | step _ _ b h =>
      cases h
      have h0 := terminal a b c
      omega
  | stay a h ih =>
    intro c t p
    cases p with
    | step _ _ b q =>
      have h1 := ih q
      have h2 := first a b c
      omega
  | pair a x h ih =>
    intro c t p
    cases p with
    | step _ _ b q =>
      cases q with
      | step _ _ d r =>
        have h1 := ih r
        have h2 := nextPair a b c x d
        omega

theorem twoUnits {a xs n t} {z : ℕ} (g : Greedy a xs n)
    (p : Fits a xs t) (paid : t ≤ 2*z) : n ≤ 2*z := by
  have b := minimal g p
  simp [miss] at b
  omega

#print axioms PrefixHoles.minimal
#print axioms PrefixHoles.twoUnits
end PrefixHoles
