import PhysicalPnp.ShellCursorTape
import Mathlib.Data.Fintype.EquivFin

/-! A single finite native tape machine runs the cursor program directly from
the original binary word and certificate. The time bound includes boot, every
outward and return trip, mutable storage, and the Boolean halt. -/

namespace PhysicalPnp.ShellCursor

open ConeLoader

theorem follows [DecidableEq R] (P : Program R A Q) {x w : Word} {k l : Q ⊕ Bool}
    {b c : Bank R A} {t : ℕ} (path : Path P x w k b t l c)
    (h : ℕ) (bound : ∀ r, b.pos r ≤ h) :
    ∃ u ≤ t * (2*h+t+3),
      (Tape.table P).run (Tape.frame P x w k b) u = Tape.frame P x w l c := by
  induction path generalizing h with
  | nil => exact ⟨0, by simp, rfl⟩
  | @step q b t l c rest ih =>
    let r := P.select q
    let i := b.pos r
    let a := P.act q (view x w b r)
    let cost := i + 2 + (advance a.move i + 1)
    obtain ⟨u, hu, ran⟩ := ih (h+1) (store_bound b r a bound)
    refine ⟨cost+u, ?_, ?_⟩
    · have inc := advance_bound a.move i
      have hi : i ≤ h := bound r
      calc cost+u ≤ (2*h+4) + t*(2*(h+1)+t+3) := Nat.add_le_add (by dsimp [cost]; omega) hu
           _ = (t+1)*(2*h+(t+1)+3) := by ring
    · rw [Table.run_add, show (Tape.table P).run (Tape.frame P x w (.inl q) b) cost =
          Tape.frame P x w (step P x w q b).1 (step P x w q b).2 from Tape.instruction ..]
      exact ran

noncomputable def machine [Fintype R] [DecidableEq R] [Fintype A] [Fintype Q]
    (P : Program R A Q) : Machine :=
  (Tape.table P).machine (Fintype.equivFin _) (Fintype.equivFin _)

/-- For t cursor operations from blank work storage, one head needs at most
1+t(t+3) transitions. The clock is independent of the certificate contents. -/
theorem native [Fintype R] [DecidableEq R] [Fintype A] [Fintype Q]
    (P : Program R A Q) {x w : Word} {t : ℕ} {answer : Bool} {out : Bank R A}
    (path : Path P x w (.inl P.start) (initial P) t (.inr answer) out) :
    ((machine P).run ((machine P).initial x w) (1+t*(t+3))).control = .halt answer := by
  obtain ⟨u, hu, run⟩ := follows P path 0 (fun _ => le_refl _)
  have halted := (Tape.table P).machine_halts_pair (Fintype.equivFin _) (Fintype.equivFin _)
    x w (1+u) answer (by
      rw [Table.run_add, show (Tape.table P).run ((Tape.table P).initialPair x w) 1 =
        Tape.frame P x w (.inl P.start) (initial P) from Tape.boot P x w, run]
      rfl)
  exact (machine P).halt_persists _ (by simp at hu; omega) halted

noncomputable def clock (p : Polynomial ℕ) : Polynomial ℕ := 1 + p*(p+3)

theorem clock_covers (p : Polynomial ℕ) {n t : ℕ} (budget : t ≤ p.eval n) :
    1+t*(t+3) ≤ (clock p).eval n := by
  simp only [clock, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_ofNat]
  gcongr

/-- The same compiled machine handles every raw pair, including malformed
public words. The only certificate promise used here is its length. -/
theorem verifier [Fintype R] [DecidableEq R] [Fintype A] [Fintype Q]
    (P : Program R A Q) (s p : Polynomial ℕ) (check : Word → Word → Bool)
    (works : ∀ x w : Word, w.length ≤ s.eval x.length → ∃ t ≤ p.eval x.length,
      ∃ out, Path P x w (.inl P.start) (initial P) t (.inr (check x w)) out) :
    ∀ x w : Word, w.length ≤ s.eval x.length →
      ((machine P).run ((machine P).initial x w) ((clock p).eval x.length)).control =
        .halt (check x w) := by
  intro x w short
  obtain ⟨t, budget, out, path⟩ := works x w short
  exact (machine P).halt_persists _ (clock_covers p budget) (native P path)

theorem inP [Fintype R] [DecidableEq R] [Fintype A] [Fintype Q]
    (P : Program R A Q) (p : Polynomial ℕ) (L : Language)
    (works : ∀ x : Word, ∃ t ≤ p.eval x.length,
      ∃ out, Path P x [] (.inl P.start) (initial P) t (.inr (L x)) out) : InP L := by
  refine ⟨machine P, clock p, fun x => ?_⟩
  obtain ⟨t, budget, out, path⟩ := works x
  exact (machine P).halt_persists _ (clock_covers p budget) (native P path)

theorem inNP [Fintype R] [DecidableEq R] [Fintype A] [Fintype Q]
    (P : Program R A Q) (s p : Polynomial ℕ) (check : Word → Word → Bool) (L : Language)
    (works : ∀ x w : Word, w.length ≤ s.eval x.length → ∃ t ≤ p.eval x.length,
      ∃ out, Path P x w (.inl P.start) (initial P) t (.inr (check x w)) out)
    (spec : ∀ x, L x = true ↔ ∃ w : Word, w.length ≤ s.eval x.length ∧ check x w = true) :
    InNP L := by
  have runs := verifier P s p check works
  refine ⟨machine P, s, clock p, fun x w hw => ⟨_, runs x w hw⟩, fun x => (spec x).trans ?_⟩
  apply exists_congr
  intro w
  apply and_congr_right
  intro short
  rw [runs x w short]
  exact ⟨congrArg Control.halt, Control.halt.inj⟩

end PhysicalPnp.ShellCursor
