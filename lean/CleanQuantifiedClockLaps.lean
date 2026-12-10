import Std.Tactic

/-! A pair of scratch bits per depth, reused by both children. The five segments
are left, right, combine, inverse right, inverse left. Each child's operator is
an involution even on dirty memory, so this implements its own reversal. -/
namespace CleanQuantifiedClockLaps

inductive Tree : Nat → Type where
  | leaf (value : Bool) : Tree 0
  | node (isOr : Bool) (left right : Tree d) : Tree (d+1)

def combine (isOr a b : Bool) := if isOr then a || b else a && b

def truth : Tree d → Bool
  | .leaf v => v
  | .node q l r => combine q (truth l) (truth r)

def Memory : Nat → Type
  | 0 => Unit
  | d+1 => Bool × Bool × Memory d

def clear : (d : Nat) → Memory d
  | 0 => ()
  | d+1 => (false, false, clear d)

def run : {d : Nat} → Tree d → Bool × Memory d → Bool × Memory d
  | _, .leaf v, (z, m) => (xor z v, m)
  | _, .node q l r, (z, a, b, m) =>
    let (a', m₁) := run l (a, m)
    let (b', m₂) := run r (b, m₁)
    let (b'', m₃) := run r (b', m₂)
    let (a'', m₄) := run l (a', m₃)
    (xor z (combine q a' b'), a'', b'', m₄)

private theorem xor_twice (a b : Bool) : xor (xor a b) b = a := by
  cases a <;> cases b <;> rfl

theorem dirty_involution (tree : Tree d) (input : Bool × Memory d) :
    run tree (run tree input) = input := by
  induction tree with
  | leaf v =>
    obtain ⟨z, m⟩ := input
    simp only [run, xor_twice]
  | node q l r il ir =>
    obtain ⟨z, a, b, m⟩ := input
    obtain ⟨a', m₁, hl⟩ : ∃ a' m₁, run l (a, m) = (a', m₁) :=
      ⟨(run l (a, m)).1, (run l (a, m)).2, rfl⟩
    obtain ⟨b', m₂, hr⟩ : ∃ b' m₂, run r (b, m₁) = (b', m₂) :=
      ⟨(run r (b, m₁)).1, (run r (b, m₁)).2, rfl⟩
    have backL := il (a, m)
    have backR := ir (b, m₁)
    rw [hl] at backL
    rw [hr] at backR
    simp only [run, hl, hr, backR, backL, xor_twice]

theorem clean_run (tree : Tree d) (z : Bool) :
    run tree (z, clear d) = (xor z (truth tree), clear d) := by
  induction tree generalizing z with
  | leaf => rfl
  | node q l r il ir =>
    simp only [clear, run, truth, il, ir, Bool.false_xor, Bool.xor_self]

def laps (tree : Tree d) : Nat → Bool × Memory d → Bool × Memory d
  | 0, input => input
  | n+1, input => run tree (laps tree n input)

theorem false_laps (tree : Tree d) (h : truth tree = false) (n : Nat) (z : Bool) :
    laps tree n (z, clear d) = (z, clear d) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [laps, ih, clean_run, h, Bool.xor_false]

theorem clean_target_reachable (tree : Tree d) :
    (∃ n, laps tree n (false, clear d) = (true, clear d)) ↔ truth tree = true := by
  constructor
  · rintro ⟨n, hn⟩
    cases h : truth tree with
    | false => simp [false_laps tree h n] at hn
    | true => rfl
  · intro h
    exact ⟨1, by simp [laps, clean_run, h]⟩

#print axioms dirty_involution
#print axioms clean_run
#print axioms false_laps
#print axioms clean_target_reachable

end CleanQuantifiedClockLaps
