import Std.Tactic

namespace TwoOmissionsAtAPublicMatchingCut

inductive Shore where
  | row | col
  deriving DecidableEq, Repr

/-- A row contact is an edge from one of the two old rows to the pair's column.
A column contact is an edge from the pair's row to an old column. -/
inductive Contact where
  | row | otherRow | col | otherCol
  deriving DecidableEq, Repr

def required : Shore → Shore → Contact → Bool
  | .row, .row, h => h == .col || h == .otherCol
  | .row, .col, h => h == .otherRow
  | .col, .row, h => h == .otherCol
  | .col, .col, h => h == .row || h == .otherRow

def first : Shore → Contact
  | .row => .row
  | .col => .col

def reply : Shore → Shore → Contact
  | .row, .row => .col
  | .row, .col => .otherRow
  | .col, .row => .otherCol
  | .col, .col => .row

/-- Kill the currently selected pad orientation by a new edge deletion. The initial
contact and the new contact admit at least one orientation for either old omission. -/
theorem both_omissions_survive (mode orientation : Shore) :
    required mode orientation (first mode) = false ∧
    reply mode orientation ≠ first mode ∧
    required mode orientation (reply mode orientation) = true ∧
    ∀ other : Shore, ∃ pad : Shore, required other pad (first mode) = false ∧
                         required other pad (reply mode orientation) = false := by
  cases mode <;> cases orientation <;> constructor <;> try rfl
  all_goals refine ⟨by decide, by decide, ?_⟩
  all_goals intro other; cases other
  all_goals first | exact ⟨.row, by decide, by decide⟩ | exact ⟨.col, by decide, by decide⟩

/-- Each first-phase contact appears in two of the four row/column choices, and the
current old word loses its edge in at least two of those choices. -/
theorem choose_two_buckets (r₀ r₁ c₀ c₁ h₀₀ h₀₁ h₁₀ h₁₁ : Nat)
    (hits : 2 ≤ h₀₀+h₀₁+h₁₀+h₁₁) :
    let p := r₀+r₁+c₀+c₁+1
    p ≤ 2*(r₀+c₀+h₀₀) ∨ p ≤ 2*(r₀+c₁+h₀₁) ∨
    p ≤ 2*(r₁+c₀+h₁₀) ∨ p ≤ 2*(r₁+c₁+h₁₁) := by
  dsimp
  omega

#print axioms both_omissions_survive
#print axioms choose_two_buckets
end TwoOmissionsAtAPublicMatchingCut
