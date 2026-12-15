import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Basic

/-!
Rows 1 and 2 within an anchor have been toggled by the clean check bit.
The rows in a spoiled anchor can be arbitrary. Binary strings are offsets
from the known binary center. The hypotheses of 'nearby' describe the two
restrictions of the mixed matrix, the check expansion on the actual defect,
and a sparse contaminating map (one possible anchor per changed position).
-/

namespace PublicGuardDistance

abbrev Letter := Fin 3

def syndrome (a b c : Letter) : List Bool :=
  [(a == 0) ^^ (b == 0), (b == 0) ^^ (c == 0), (a == 1) ^^ (b == 1),
   (a == 2) ^^ (c == 1), (b == 2) ^^ (c == 2)]

def bad := [false,true,true,false,false]

theorem blocked (a b c : Letter) : syndrome a b c ≠ bad := by decide +revert

theorem anchor (a b c : Letter) :
    syndrome a b c = [false,false,false,false,false] ↔
      a = 0 ∧ b = 0 ∧ c = 0 := by decide +revert

/-- Send the differences of a word including its two boundary bits.
The far end is pinned to zero. -/
def edges (prev : Bool) : List Bool → List Bool
  | [] => [prev]
  | a::xs => (prev ^^ a) :: edges a xs

def recover (prev : Bool) : List Bool → List Bool
  | [] => []
  | [_] => []
  | d::e::rest => (prev ^^ d) :: recover (prev ^^ d) (e::rest)

def parity : List Bool → Bool
  | [] => false
  | b::ys => b ^^ parity ys

theorem solve (prev : Bool) (xs ys : List Bool) (h : ys ≠ []) :
    edges prev xs = ys ↔ parity ys = prev ∧ xs = recover prev ys := by
  induction xs generalizing prev ys with
  | nil =>
    match ys with
    | [y] => cases prev <;> cases y <;> decide
    | _::_::_ => simp [edges,recover]
  | cons x xs ih =>
    match ys with
    | [y] => cases xs <;> simp [edges, recover]
    | d::e::ys =>
      rw [edges,List.cons.injEq,ih _ _ (by simp),recover,List.cons.injEq]
      have fix : parity (d::e::ys) = (d ^^ parity (e::ys)) := rfl
      rw [fix]
      cases prev <;> cases x <;> cases d <;> cases hy : parity (e::ys) <;> simp

variable {I G W : Type*}

/-- d > 2w implies the systematic parity block is heavier than the defect. -/
theorem heavier (errors : Finset I) (checks : Finset G) (d : ℕ)
    (distance : d ≤ errors.card + checks.card) (inside : 2 * errors.card < d) :
    errors.card < checks.card := by omega

variable [DecidableEq G]

theorem clean (errors : Finset I) (checks : Finset G) (risk : I → G)
    (heavy : errors.card < checks.card) :
    ∃ g ∈ checks, g ∉ errors.image risk := by
  by_contra! h
  have sub : checks ⊆ errors.image risk := fun g hg => h g hg
  exact not_lt.mpr ((Finset.card_le_card sub).trans Finset.card_image_le) heavy

theorem nearby (errors : Finset I) (checks : Finset G) (risk : I → G)
    (heavy : errors.card < checks.card)
    (v : W) (linear : List Bool → W → Prop) (target : List Bool)
    (nz : target ≠ []) (side : parity target = false ↔ errors.card % 2 = 1)
    (binary : ∀ x, linear x v ↔ edges false x = target)
    (trits : ∀ y, linear (List.replicate target.length.pred false) y →
      ∀ g ∈ checks, g ∉ errors.image risk → ∃ a b c, syndrome a b c = bad)
    (x : List Bool) (y : W) :
    ((x = List.replicate target.length.pred false ∨ y = v) ∧ linear x y) ↔
       errors.card % 2 = 1 ∧ x = recover false target ∧ y = v := by
  obtain ⟨g,hg,ok⟩ := clean errors checks risk heavy
  constructor
  · rintro ⟨rfl|rfl,h⟩
    · obtain ⟨a,b,c,eq⟩ := trits _ h g hg ok
      exact (blocked a b c eq).elim
    · obtain ⟨p,answer⟩ := (solve _ _ _ nz).mp ((binary x).mp h)
      exact ⟨side.mp p,answer,rfl⟩
  · rintro ⟨odd,rfl,rfl⟩
    exact ⟨Or.inr rfl,(binary _).mpr ((solve _ _ _ nz).mpr ⟨side.mpr odd,rfl⟩)⟩

#print axioms blocked
#print axioms anchor
#print axioms solve
#print axioms heavier
#print axioms nearby

end PublicGuardDistance
