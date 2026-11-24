import PhysicalPnp.PaddedOracleCollapse

/-! Keep an arbitrary external memory unchanged at every tested address
length through B, while reserving all self-answering addresses above B. -/
namespace PhysicalPnp.PaddedOracle

noncomputable def later (q : Budgets) (B : ℕ) (i : ℕ) : Polynomial ℕ := q i + Polynomial.C B

theorem later_eval (q : Budgets) (B i n : ℕ) : (later q B i).eval n = (q i).eval n + B := by
  simp [later]

theorem unchanged (V : Verifiers) (q s : Budgets) (B : ℕ) (base : Memory) (w : Word)
    (short : w.length ≤ B) : withBackground V (later q B) s base w = base w := by
  have away (i : ℕ) (x : Word) : w ≠ address (later q B) i x := by
    intro eq
    have bound := (fits (later q B) i x.length).2
    rw [later_eval, ← length_address, ← eq] at bound
    omega
  rw [withBackground, assembleMemory.eq_1]
  rcases e : decode w with ⟨i,x⟩
  simp [requestAt_eq, away]

theorem extending_read (V : Verifiers) (q s : Budgets) (B : ℕ) (base : Memory) (i : ℕ) (x : Word)
    (bounded : ∀ w, w.length ≤ (s i).eval x.length → Within (V i x w) ((q i).eval x.length)) :
    let O := withBackground V (later q B) s base
    (fetch (later q B) i x).cost O = 1 ∧ ((fetch (later q B) i x).run O = true ↔
      ∃ w : Word, w.length ≤ (s i).eval x.length ∧ (V i x w).run O = true) := by
  apply with_background_read
  intro w hw a v r mem
  rw [later_eval]
  exact (bounded w hw a v r mem).trans (Nat.le_add_right _ _)

end PhysicalPnp.PaddedOracle
