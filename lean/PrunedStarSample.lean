import Std.Tactic

namespace PrunedStarSample

/-- Each sampled equation carries its retained bit and its candidate's mismatch bit. -/
abbrev Record := Bool × Bool

def errors (s : List Record) : Nat := (s.filter Prod.snd).length
def kept (s : List Record) : List Record := s.filter Prod.fst
def removed (s : List Record) : Nat := (s.filter (fun r => !r.1)).length

theorem sizePartition (s : List Record) : (kept s).length + removed s = s.length := by
  induction s with
  | nil => rfl
  | cons r s ih =>
    rcases r with ⟨flag, bit⟩
    cases flag <;> simp [kept,removed] at * <;> omega

theorem errorPartition (s : List Record) : errors s ≤ errors (kept s) + removed s := by
  induction s with
  | nil => decide
  | cons r s ih =>
    rcases r with ⟨flag, bit⟩
    cases flag <;> cases bit <;> simp [kept,removed,errors] at * <;> omega

/-- A candidate selected after observing the thinned instance still meets the
loss bound used in the simultaneous finite-population transfer. -/
theorem tolerantTransfer (s : List Record)
    (degreeTrim : 10000 * removed s ≤ s.length)
    (candidate : 10000 * errors (kept s) ≤ (kept s).length) :
    4000 * errors s ≤ s.length := by
  have h := sizePartition s
  have k := errorPartition s
  omega

theorem retainedErrors (s : List Record) : errors (kept s) ≤ errors s := by
  induction s with
  | nil => decide
  | cons r s ih =>
    rcases r with ⟨flag, bit⟩
    cases flag <;> cases bit <;> simp [kept,errors] at * <;> omega

theorem honestTransfer (s : List Record)
    (degreeTrim : 10000 * removed s ≤ s.length)
    (honest : 2000000 * errors s ≤ s.length) :
    1000000 * errors (kept s) ≤ (kept s).length := by
  have h := sizePartition s
  have k := retainedErrors s
  omega

#print axioms tolerantTransfer
#print axioms honestTransfer

end PrunedStarSample
