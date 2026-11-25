import PhysicalPnp.WiringNineRegeneration

/-! Exact memory for a reusable phase port receiving an arbitrary number
of unit pulses. A prescribed pair of completed SAT files requires its own
reachability argument before this streaming lower bound applies. -/
namespace PhysicalPnp.WiringNinePhase.Pulse

structure Port (S : Type*) where
  initial : S
  tick : S → S
  zero : S → Bool

def after (p : Port S) (n : ℕ) := p.tick^[n] p.initial

def Correct (p : Port S) := ∀ n, p.zero (after p n)=decide (n%9=0)

theorem prefix_distinct (p : Port S) (ok : Correct p) :
    Function.Injective (fun i : Fin 9 => after p i.val) := by
  intro i j collide
  change after p i.val=after p j.val at collide
  let rest := 9-i.val
  have later (k : ℕ) : after p (k+rest)=p.tick^[rest] (after p k) := by
    rw [Nat.add_comm,after,Function.iterate_add_apply]; rfl
  have same : p.zero (after p (i.val+rest))=p.zero (after p (j.val+rest)) := by
    rw [later,later,collide]
  rw [ok,ok] at same
  have hit : (i.val+rest)%9=0 := by dsimp [rest]; omega
  have other : (j.val+rest)%9=0 := of_decide_eq_true (by simpa only [hit,decide_true] using same.symm)
  apply Fin.ext
  dsimp [rest] at other
  omega

theorem state_count [Fintype S] (p : Port S) (ok : Correct p) : 9 ≤ Fintype.card S := by
  simpa using Fintype.card_le_of_injective _ (prefix_distinct p ok)

theorem bits (p : Port (Fin (2^b))) (ok : Correct p) : 4≤b := by
  have h := state_count p ok
  simp only [Fintype.card_fin] at h
  by_contra! bad
  interval_cases b <;> contradiction

def nine : Port (ZMod 9) := ⟨0,fun x => x+1,fun x => decide (x=0)⟩

theorem attained : Correct nine := by
  have phase (n : ℕ) : after nine n=(n:ZMod 9) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [after,Function.iterate_succ_apply']
      change after nine n+1=_
      rw [ih,Nat.cast_succ]
  intro n
  rw [phase]
  change decide ((n:ZMod 9)=0)=decide (n%9=0)
  simp only [ZMod.natCast_zmod_eq_zero_iff_dvd,Nat.dvd_iff_mod_eq_zero]

end PhysicalPnp.WiringNinePhase.Pulse
