import MovingDefectAtAClockedRead

/-! Case-indexed certificates against actual clocked runs.
A failed local validation has a finite computation ending in rejection.
The local computation proof and the opposing acceptance premise give a
block ending in the requested assertion, even for malformed rows. -/

namespace FrozenReplay

variable {Code Name : Type}

def before (s : Nat → Name) (i : Nat) (p : Name) : Prop :=
  ∃ j, j < i ∧ s j = p

structure Format (Code Name : Type) where
  last : Nat
  bot : Name
  check : Code → Code → Nat → Bool
  read : Code → Code → Nat → Name
  endrow : ∀ c d, read c d last = bot
  step : Code → (Name → Prop) → Name → Prop
  mono : ∀ d P Q y, (∀ x, P x → Q x) → step d P y → step d Q y
  good : ∀ c d i, i ≤ last → check c d i = true →
    step d (before (read c d) i) (read c d i)

namespace Format
variable (F : Format Code Name)

def valid (c : Code) := ∀ d i, i ≤ F.last → F.check c d i = true

/-- For case d every acceptance assumption in the proof comes from
the d-th candidate. When c passes, case c is available. -/
theorem diagonal (c : Code) (h : F.valid c) (trueAt : Name → Prop)
    (sound : (∀ e j, j ≤ F.last → F.check c e j = true) →
      ∀ P x, (∀ z, P z → trueAt z) → F.step c P x → trueAt x) :
    trueAt F.bot := by
  suffices all : ∀ i, i ≤ F.last → trueAt (F.read c c i) by
    simpa only [F.endrow] using all F.last (Nat.le_refl _)
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    refine sound h _ _ ?_ (F.good c c i hi (h c i hi))
    rintro z ⟨j, hj, rfl⟩
    exact ih j hj (by omega)

theorem noValid {V E : Type} (G : ClockedReads.Graph V E) (c : Code)
    (localView : (∀ e j, j ≤ F.last → F.check c e j = true) →
      ∃ A : ClockedReads.Attempt G, ClockedReads.passes G A) :
    ¬F.valid c := by
  intro ok
  obtain ⟨A,h⟩ := localView ok
  exact ClockedReads.noCommonProof G A h

/-- At inner slots use the step-by-step failed computation or harmless
padding. At the final slot a good original row can be replayed using
the earlier blocks' final slots. -/
structure Blocks (d : Code) where
  extra : Nat
  body : Nat → Nat → Name
  out : ∀ i, body i extra = F.read d d i
  inner : ∀ i, i ≤ F.last → ∀ j, j < extra →
    F.step d (before (body i) j) (body i j)
  failure : ∀ i, i ≤ F.last → F.check d d i = false →
    F.step d (before (body i) extra) (body i extra)

namespace Blocks
variable {F} {d : Code} (B : F.Blocks d)

def width := B.extra + 1

def slot (i j : Nat) := i * B.width + j

def rows (n : Nat) := B.body (n / B.width) (n % B.width)

theorem atSlot (i j : Nat) (hj : j < B.width) :
    B.rows (B.slot i j) = B.body i j := by
  have hm : 0 < B.width := Nat.succ_pos _
  unfold rows slot
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hj,
    Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

theorem replay (i : Nat) (hi : i ≤ F.last) (j : Nat) (hj : j < B.width) :
    F.step d (before B.rows (B.slot i j)) (B.rows (B.slot i j)) := by
  have he : B.extra < B.width := Nat.lt_succ_self _
  have within : ∀ v, before (B.body i) j v → before B.rows (B.slot i j) v := by
    rintro v ⟨k,hk,rfl⟩
    exact ⟨B.slot i k, Nat.add_lt_add_left hk _, B.atSlot i k (Nat.lt_trans hk hj)⟩
  rw [B.atSlot i j hj]
  by_cases endAt : j = B.extra
  · subst j
    cases h : F.check d d i with
    | false => exact F.mono d _ _ _ within (B.failure i hi h)
    | true =>
      rw [B.out]
      refine F.mono d _ _ _ ?_ (F.good d d i hi h)
      rintro v ⟨k,hk,rfl⟩
      refine ⟨B.slot k B.extra, ?_, (B.atSlot k _ he).trans (B.out k)⟩
      exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hk (Nat.succ_pos _)) _
  · have hj' : j < B.extra := by unfold width at hj; omega
    exact F.mono d _ _ _ within (B.inner i hi j hj')

theorem finish : B.rows (B.slot F.last B.extra) = F.bot := by
  rw [B.atSlot F.last _ (Nat.lt_succ_self _), B.out, F.endrow]

theorem length : B.slot F.last B.extra + 1 = (F.last + 1) * B.width := by
  rw [slot, Nat.add_assoc, Nat.succ_mul]
  rfl

end Blocks
end Format
end FrozenReplay

#print axioms FrozenReplay.Format.diagonal
#print axioms FrozenReplay.Format.noValid
#print axioms FrozenReplay.Format.Blocks.replay
#print axioms FrozenReplay.Format.Blocks.finish
#print axioms FrozenReplay.Format.Blocks.length
