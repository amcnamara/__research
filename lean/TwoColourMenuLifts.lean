import Std

/- The two low bits are the marks after removing the incidence coordinates.
   Restricting to a pair leaves one bit. Independent components are then
   combined by a switch in each, with no assumption on the other edges. -/
namespace TwoColourMenuLifts
abbrev Mark := Bool × Bool

def add (a b : Mark) : Mark := (a.1 ^^ b.1, a.2 ^^ b.2)
def line (a b : Mark) : Bool := (a.1 && b.2) ^^ (a.2 && b.1)

theorem forced_pair (a b need : Mark) (ne : a ≠ b) :
    line (add a b) (add a need) = false ↔ need = a ∨ need = b := by
  rcases a with ⟨_|_,_|_⟩ <;> rcases b with ⟨_|_,_|_⟩ <;>
    rcases need with ⟨_|_,_|_⟩ <;> first | contradiction | decide

theorem two_switches (a b goal : Mark) (ind : line a b = true) :
    add (if line goal b then a else (false,false))
        (if line a goal then b else (false,false)) = goal := by
  rcases a with ⟨_|_,_|_⟩ <;> rcases b with ⟨_|_,_|_⟩ <;>
    rcases goal with ⟨_|_,_|_⟩ <;> first | contradiction | rfl

/- Take two actual matchings per selected component. Components that are
   not selected may use the same witness twice. -/
variable {ι : Type}
abbrev Vec (ι : Type) := ι → Bool
structure Switch (ι : Type) where
  first : Vec ι
  second : Vec ι
  take : Bool

def total (f : Switch ι → Vec ι) : List (Switch ι) → Vec ι
  | [], _ => false
  | s::T, i => f s i ^^ total f T i

def use (s : Switch ι) := if s.take then s.second else s.first
def delta (s : Switch ι) (i : ι) := s.take && (s.first i ^^ s.second i)

theorem recover (T : List (Switch ι)) (i : ι) :
    total use T i = (total Switch.first T i ^^ total delta T i) := by
  induction T with
  | nil => rfl
  | cons s T ih =>
    simp only [total, ih]
    rcases s with ⟨a,b,t⟩
    change ((if t then b else a) i ^^ (total Switch.first T i ^^ total delta T i)) =
      ((a i ^^ total Switch.first T i) ^^
        ((t && (a i ^^ b i)) ^^ total delta T i))
    cases t
    · change (a i ^^ (total Switch.first T i ^^ total delta T i)) = _
      cases a i <;> cases total Switch.first T i <;> cases total delta T i <;> rfl
    · change (b i ^^ (total Switch.first T i ^^ total delta T i)) = _
      cases a i <;> cases b i <;> cases total Switch.first T i <;>
        cases total delta T i <;> rfl

#print axioms forced_pair
#print axioms two_switches
#print axioms recover
end TwoColourMenuLifts
