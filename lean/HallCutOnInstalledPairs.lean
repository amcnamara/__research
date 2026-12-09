import Std.Tactic

namespace HallCutOnInstalledPairs

/-- An ordinary directed walk after contracting the public missing pairs. -/
inductive Reach {V : Type} (edge : V → V → Prop) (s : V) : V → Prop where
  | start : Reach edge s s
  | step {x y} : Reach edge s x → edge x y → Reach edge s y

theorem cut_exists {V : Type} (edge : V → V → Prop) (s t : V) :
    (∃ cut : V → Prop, cut s ∧ ¬ cut t ∧ ∀ x y, cut x → edge x y → cut y) ↔
    ¬ Reach edge s t := by
  constructor
  · rintro ⟨cut, source, sink, closed⟩ path
    have inside : ∀ v, Reach edge s v → cut v := by
      intro v walk
      induction walk with
      | start => exact source
      | step _ next ih => exact closed _ _ ih next
    exact sink (inside t path)
  · intro h
    exact ⟨Reach edge s, .start, h, fun _ _ path next => .step path next⟩

/-- For pair i, false names the source-to-column edge and true names the row-to-sink edge.
Only the first k pairs have had one of their two positive permissions deleted. -/
def permission (k : Nat) (fixed : Nat → Bool) (i : Nat) (side : Bool) : Bool :=
  if i < k then decide (side = fixed i) else true

def forced (reader : (Nat → Bool → Bool) → Nat → Bool) : Nat → Nat → Bool
  | 0 => fun _ => false
  | k+1 => fun i => if i = k then !(reader (permission k (forced reader k)) k)
                      else forced reader k i

theorem each_input_has_a_word (k : Nat) (fixed : Nat → Bool) (i : Nat) :
    permission k fixed i (fixed i) = true := by
  simp [permission]

theorem only_one_raw_deletion (reader) (k i : Nat) (side : Bool) :
    permission (k+1) (forced reader (k+1)) i side =
      (permission k (forced reader k) i side &&
        !(decide (i = k) && decide (side = reader (permission k (forced reader k)) k))) := by
  by_cases h : i = k
  · subst i
    cases hbit : reader (permission k (forced reader k)) k <;>
      cases side <;> simp [permission, forced, hbit]
  · by_cases hlt : i < k
    · simp [permission, forced, h, hlt, Nat.lt_trans hlt (Nat.lt_succ_self k)]
    · have hle : ¬ i < k+1 := by omega
      simp [permission, hlt, hle, h]

theorem forced_change (r : Nat) (reader : (Nat → Bool → Bool) → Nat → Bool)
    (valid : ∀ k f, k ≤ r → ∀ i, i < r →
      permission k f i (reader (permission k f) i) = true)
    (k : Nat) (hk : k < r) :
    reader (permission (k+1) (forced reader (k+1))) k =
      !(reader (permission k (forced reader k)) k) := by
  have h := valid (k+1) (forced reader (k+1)) (by omega) k hk
  simpa [permission, forced] using h

#print axioms cut_exists
#print axioms only_one_raw_deletion
#print axioms forced_change
end HallCutOnInstalledPairs
