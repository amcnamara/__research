import Mathlib.Tactic

namespace RecoveringOppositeSelectorSpaces

variable {K V Y : Type*} [Field K] [AddCommGroup V] [Module K V]

def gate (b : Bool) (v : V) (z : Bool × Y) : V :=
  if z.1 = b then v else 0

/-- Single out a selector. All other selector rows depend on the
    remaining assignment only. -/
def Split (T : Set (Bool × Y → V)) (L : Bool → Submodule K V) : Prop :=
  ∀ f ∈ T, (∃ h : Y → V, ∀ b y, f (b, y) = h y) ∨
    ∃ b v, v ∈ L b ∧ f = gate b v

theorem decompose {T : Set (Bool × Y → V)} {L : Bool → Submodule K V}
    (hs : Split T L) (f : Bool × Y → V) (hf : f ∈ Submodule.span K T) :
    ∃ (u : Bool → V) (h : Bool × Y → V),
      (∀ i, u i ∈ L i) ∧ h ∈ Submodule.span K T ∧
      (∀ i j y, h (i, y) = h (j, y)) ∧ ∀ i y, f (i, y) = u i + h (i, y) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    rcases hs f hf with ⟨h, eq⟩ | ⟨b, v, hv, rfl⟩
    · exact ⟨0, f, fun i => (L i).zero_mem, Submodule.subset_span hf,
        fun i j y => (eq i y).trans (eq j y).symm, by simp⟩
    · refine ⟨fun i => if i = b then v else 0, 0, ?_, Submodule.zero_mem _, ?_, ?_⟩
      · intro i
        by_cases e : i = b
        · subst i
          simpa using hv
        · simp [e]
      · intros; rfl
      · simp [gate]
  | zero => exact ⟨0, 0, fun i => (L i).zero_mem, Submodule.zero_mem _, by simp, by simp⟩
  | add f g _ _ ih jh =>
    obtain ⟨u, h, hu, hh, ih, df⟩ := ih
    obtain ⟨v, k, hv, hk, ik, dg⟩ := jh
    refine ⟨u + v, h + k, fun i => (L i).add_mem (hu i) (hv i),
      Submodule.add_mem _ hh hk, ?_, ?_⟩
    · intro i j y
      simp only [Pi.add_apply, ih i j y, ik i j y]
    · intro i y
      simp only [Pi.add_apply, df, dg]
      abel
  | smul a f _ ih =>
    obtain ⟨u, h, hu, hh, ih, df⟩ := ih
    refine ⟨a • u, a • h, fun i => (L i).smul_mem a (hu i),
      Submodule.smul_mem _ a hh, ?_, ?_⟩
    · intro i j y
      simp only [Pi.smul_apply, ih i j y]
    · simp only [Pi.smul_apply, df, smul_add, implies_true]

/-- A newly observed signed branch differs from an old branch by
    an unconditional form of the same measured span. -/
theorem moduloConstant {T : Set (Bool × Y → V)} {L : Bool → Submodule K V}
    (hs : Split T L) (b : Bool) (v : V)
    (hv : gate b v ∈ Submodule.span K T) :
    ∃ u ∈ L b, (fun _ : Bool × Y => v - u) ∈ Submodule.span K T := by
  obtain ⟨u, h, hu, hh, hi, eq⟩ := decompose hs _ hv
  refine ⟨u b, hu b, ?_⟩
  have same : (fun _ : Bool × Y => v - u b) = h := by
    funext z
    obtain ⟨i, y⟩ := z
    rw [hi i b y]
    have e : v = u b + h (b, y) := by simpa [gate] using eq b y
    rw [e]
    abel
  exact same.symm ▸ hh

#print axioms decompose
#print axioms moduloConstant

end RecoveringOppositeSelectorSpaces
