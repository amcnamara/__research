import Std

/-! A single path of literal pins finds an incorrect trial whenever two target values differ. -/
namespace EliminatingFalseProjectiveTrials

variable {K : Type}

/-- The value at a parent with local activity pair `u` is a function of its two pinned children. -/
abbrev Combine (K : Type) := K × K → K → K → K

def identityAt (join : Combine K) (f : List Bool → K) (bits : List Bool) (u : K × K) : Prop :=
  f bits = join u (f (false :: bits)) (f (true :: bits))

/-- A refutation inspects at most one child at each site. The prefix is kept in reverse order. -/
inductive Refutation (join : Combine K) (truth f g : List Bool → K) :
    List (K × K) → List Bool → Prop where
  | terminal {bits} (wrong : f bits ≠ truth bits ∨ g bits ≠ truth bits) :
      Refutation join truth f g [] bits
  | localFailure {u rest bits}
      (wrong : ¬ identityAt join f bits u ∨ ¬ identityAt join g bits u) :
      Refutation join truth f g (u :: rest) bits
  | descend {u rest bits} (b : Bool) (distinct : f (b :: bits) ≠ g (b :: bits))
      (child : Refutation join truth f g rest (b :: bits)) :
      Refutation join truth f g (u :: rest) bits

/-- The trials can be arbitrary functions. Only one genuine target consistently passes the checks. -/
theorem pinDisagreement [DecidableEq K] (join : Combine K)
    (truth f g : List Bool → K) (sites : List (K × K)) (bits : List Bool)
    (distinct : f bits ≠ g bits) : Refutation join truth f g sites bits := by
  induction sites generalizing bits with
  | nil =>
    apply Refutation.terminal
    cases decEq (f bits) (truth bits) with
    | isTrue h => exact Or.inr (fun hg => distinct (h.trans hg.symm))
    | isFalse h => exact Or.inl h
  | cons u rest ih =>
    cases decEq (f bits) (join u (f (false :: bits)) (f (true :: bits))) with
    | isFalse hf => exact Refutation.localFailure (Or.inl hf)
    | isTrue hf =>
      cases decEq (g bits) (join u (g (false :: bits)) (g (true :: bits))) with
      | isFalse hg => exact Refutation.localFailure (Or.inr hg)
      | isTrue hg =>
        cases decEq (f (false :: bits)) (g (false :: bits)) with
        | isFalse hz => exact Refutation.descend false hz (ih _ hz)
        | isTrue hz =>
          have ho : f (true :: bits) ≠ g (true :: bits) := by
            intro equal
            apply distinct
            calc
              f bits = join u (f (false :: bits)) (f (true :: bits)) := hf
              _ = join u (g (false :: bits)) (g (true :: bits)) := by rw [hz, equal]
              _ = g bits := hg.symm
          exact Refutation.descend true ho (ih _ ho)

end EliminatingFalseProjectiveTrials
