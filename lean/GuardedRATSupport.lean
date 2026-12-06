import Std.Tactic

/-! Greatest supported subinput of a circuit with positive prerequisites. -/
namespace GuardedRATSupport

variable {α : Type}

def Below (xs ys : List α) := ∀ i ∈ xs, i ∈ ys

def Supported (prereq : List α → α → Bool) (xs : List α) :=
  ∀ i ∈ xs, prereq xs i = true

def descend (prereq : List α → α → Bool) : Nat → List α → List α
  | 0, xs => xs
  | fuel+1, xs => descend prereq fuel (xs.filter (prereq xs))

private theorem stays (P : List α → α → Bool) (x : List α)
    (ok : Supported P x) (fuel : Nat) : descend P fuel x = x := by
  induction fuel with
  | zero => rfl
  | succ n ih => simpa only [descend, List.filter_eq_self.mpr ok] using ih

theorem reachesSupport (P : List α → α → Bool) (fuel : Nat) (x : List α)
    (enough : x.length ≤ fuel) : Supported P (descend P fuel x) := by
  induction fuel generalizing x with
  | zero =>
    have h : x = [] := List.length_eq_zero_iff.mp (by omega)
    simp [h, descend, Supported]
  | succ n ih =>
    by_cases ok : Supported P x
    · rw [stays P x ok]
      exact ok
    · have short : (x.filter (P x)).length < x.length := by
        have h := List.length_filter_le (P x) x
        have ne : (x.filter (P x)).length ≠ x.length :=
          fun eq => ok (List.length_filter_eq_length_iff.mp eq)
        omega
      exact ih _ (by omega)

theorem contained (P : List α → α → Bool) (fuel : Nat) (x : List α) :
    Below (descend P fuel x) x := by
  induction fuel generalizing x with
  | zero => exact fun _ hi => hi
  | succ n ih =>
    intro i hi
    exact (List.mem_filter.mp (ih (x.filter (P x)) i hi)).1

theorem dominates (P : List α → α → Bool)
    (mono : ∀ x y, Below x y → ∀ i, P x i = true → P y i = true)
    (z : List α) (good : Supported P z) (fuel : Nat) (x : List α) (sub : Below z x) :
    Below z (descend P fuel x) := by
  induction fuel generalizing x with
  | zero => exact sub
  | succ n ih =>
    apply ih
    intro i hi
    exact List.mem_filter.mpr ⟨sub i hi, mono z x sub i (good i hi)⟩

/-- A single monotone root after bounded descent recognizes the upward closure exactly. -/
theorem upwardAcceptance (P : List α → α → Bool) (M : List α → Prop)
    (positiveP : ∀ x y, Below x y → ∀ i, P x i = true → P y i = true)
    (positiveM : ∀ x y, Below x y → M x → M y) (x : List α) (fuel : Nat)
    (enough : x.length ≤ fuel) :
    M (descend P fuel x) ↔ ∃ z, Below z x ∧ Supported P z ∧ M z := by
  constructor
  · intro h
    exact ⟨_, contained P fuel x, reachesSupport P fuel x enough, h⟩
  · rintro ⟨z, sub, good, accepted⟩
    exact positiveM z _ (dominates P positiveP z good fuel x sub) accepted

end GuardedRATSupport
