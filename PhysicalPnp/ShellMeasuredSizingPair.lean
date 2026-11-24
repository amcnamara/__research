import PhysicalPnp.ShellMeasuredSizing
import PhysicalPnp.ShellMeasuredInputPair

/-! Join the actual two-selector bank to measured polynomial sizing. The time
selector's independent output occupies an original application cursor. -/
namespace PhysicalPnp.ShellCursor.Measured

private theorem zero_pos [DecidableEq R] (cs : List (Code.Item R)) (P : Program R A Q)
    (m : ℕ) (r : Code.Cursor cs) :
    (Code.bank cs m (initial P)).pos r = if r=Code.source cs then m else 0 := by
  induction cs with
  | nil=>
    rcases r with u|r
    · cases u; simp [Code.bank,Code.source,Sizing.pack]
    · simp [Code.bank,Code.source,Sizing.pack,initial]
  | cons item rest ih=>
    rcases r with i|r
    · simp [Code.bank,Code.source,Sizing.pack]
    · by_cases e : r=Code.source rest
      · subst r; simp [Code.bank,Code.source,Sizing.pack]
      · have ne : (Sum.inr r : Fin item.depth ⊕ Code.Cursor rest)≠Sum.inr (Code.source rest) := fun h=>e (Sum.inr.inj h)
        simpa [Code.bank,Code.source,Sizing.pack,e,ne] using ih r

theorem source_initial [DecidableEq R] (req : List (R × Polynomial ℕ)) (P : Program R A Q) (m : ℕ) :
    ShellMeasuredInput.setPosition (initial (wrapper req P)) (source req) m=bank req m (initial P) := by
  apply congrArg₂ Bank.mk
  · funext r
    change Function.update (fun _=>0) (source req) m r=(Code.bank (code req) m (initial P)).pos r
    rw [zero_pos]; simp [Function.update_apply,source]
  · change (fun _=>(Code.program (code req) P).blank)=(Code.bank (code req) m (initial P)).mem
    rw [Code.bank_mem,Code.blank]; rfl

/-- Exactly the bank furnished by the two native measurement machines. -/
theorem two_eq [DecidableEq R] (req : List (R × Polynomial ℕ)) (P : Program R A Q)
    (timeReg : R) (m t : ℕ) :
    ShellMeasuredInput.two (wrapper req P) (source req) (app req timeReg) m t=
      bank req m (ShellMeasuredInput.setPosition (initial P) timeReg t) := by
  rw [ShellMeasuredInput.two,source_initial]
  exact Code.bank_update (code req) m (initial P) timeReg t

theorem prepare_pair [DecidableEq R] (req : List (R × Polynomial ℕ)) (P : Program R A Q)
    (timeReg : R) (x w : Word) (m t : ℕ) :
    ∃u ≤ (cost req).eval m, Path (wrapper req P) x w (.inl (wrapper req P).start)
      (ShellMeasuredInput.two (wrapper req P) (source req) (app req timeReg) m t) u (.inl (body req P.start))
      (bank req m (Sizing.withSizes id m (ShellMeasuredInput.setPosition (initial P) timeReg t) req)) := by
  rw [two_eq]
  exact prepare req P x w m _

end PhysicalPnp.ShellCursor.Measured
