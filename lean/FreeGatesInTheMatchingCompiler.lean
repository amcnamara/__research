import Std.Tactic

/-! Discrete ingredients of the partially pinned positive native matching expansion. -/
namespace FreeGatesInTheMatchingCompiler

def bit (a : Bool) : Int := if a then 1 else 0
def up (a b : Bool) : Nat := if !a && b then 1 else 0
def down (a b : Bool) : Nat := up b a

def rises (a b : Bool) : List Bool → Nat
  | [] => up a b
  | h :: t => up a h + rises h b t

def falls (a b : Bool) : List Bool → Nat
  | [] => down a b
  | h :: t => down a h + falls h b t

theorem one_edge (a b : Bool) : (up a b : Int) - (down a b : Int) = bit b - bit a := by
  cases a <;> cases b <;> decide

theorem open_flow (a b : Bool) (xs : List Bool) :
    (rises a b xs : Int) - (falls a b xs : Int) = bit b - bit a := by
  induction xs generalizing a with
  | nil => exact one_edge a b
  | cons h t ih =>
    simp only [rises, falls, Int.ofNat_add]
    have first := one_edge a h
    have rest := ih h
    omega

/-- The same positive wire ratio works for either undetermined gate orientation. -/
theorem closed_directions (a : Bool) (xs : List Bool) : rises a a xs = falls a a xs := by
  have h := open_flow a a xs
  omega

/-- The exact compiler has even degrees D=2k at least beta and
ceil(log2(G+1)) <= 4 beta + 73. This bound suffices on the doubled disk. -/
theorem compiler_budget (beta k h : Nat) (cold : 128 ≤ beta) (large : beta ≤ 2*k)
    (host : h ≤ 4*beta+73) : 4*(2*k)+5*h+8 ≤ 128*k := by omega

/-- Each included lane pays for all its varying occurrence bits and the gate bits
within one clause of that lane. -/
theorem local_palette (D lanes neighbors : Nat) (used : lanes ≤ D) (touch : neighbors ≤ 2*D) :
    D+lanes+neighbors ≤ 4*D := by omega

#print axioms one_edge
#print axioms open_flow
#print axioms closed_directions
#print axioms compiler_budget
#print axioms local_palette

end FreeGatesInTheMatchingCompiler
