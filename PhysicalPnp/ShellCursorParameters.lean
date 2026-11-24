import PhysicalPnp.ShellCursorUniform

/-! Each cursor of a fixed finite application may start at its own prescribed
polynomial in the public input length. These positions are manufactured by a
single machine. No ties, distinctness or ordering of their values is required. -/

namespace PhysicalPnp.ShellCursor.Sizing

private theorem tabulate [DecidableEq R] (b : Bank R A) (f : R → Polynomial ℕ) (n : ℕ)
    (rs : List R) (nodup : rs.Nodup) (r : R) :
    (withSizes id n b (rs.map (fun i => (i,f i)))).pos r =
      b.pos r + (if r ∈ rs then (f r).eval n else 0) := by
  induction rs with
  | nil => simp [withSizes]
  | cons i rs ih =>
    obtain ⟨absent, unique⟩ := List.nodup_cons.mp nodup
    by_cases eq : r = i
    · subst r
      simp [withSizes, ih unique, absent]
    · simp [withSizes, ih unique, Function.update_of_ne eq, eq]

private theorem memory [DecidableEq R] (b : Bank R A) (n : ℕ)
    (req : List (R × Polynomial ℕ)) : (withSizes id n b req).mem = b.mem := by
  induction req with
  | nil => rfl
  | cons p rest ih => exact ih

theorem compile_parameters [Fintype R] [DecidableEq R] [Fintype A] [Fintype Q]
    (f : R → Polynomial ℕ) (P : Program R A Q) (budget : Polynomial ℕ) :
    ∃ (M : Machine) (clock : Polynomial ℕ), ∀ (x w : Word) (t : ℕ) (b : Bool) (out : Bank R A),
      t ≤ budget.eval x.length →
      Path P x w (.inl P.start) ⟨fun r => (f r).eval x.length, fun _ => P.blank⟩ t (.inr b) out →
      (M.run (M.initial x w) (clock.eval x.length)).control = .halt b := by
  classical
  let rs := (Finset.univ : Finset R).toList
  let req := rs.map (fun i => (i, f i))
  obtain ⟨M,q,works⟩ := compile_with_sizes req id P budget
  refine ⟨M,q,fun x w t b out ht path => works x w t b out ht ?_⟩
  have positions := fun r => tabulate (initial P) f x.length rs (Finset.nodup_toList _) r
  have eq : withSizes id x.length (initial P) req =
      ⟨fun r => (f r).eval x.length, fun _ => P.blank⟩ := by
    have pos : (withSizes id x.length (initial P) req).pos = fun r => (f r).eval x.length := by
      funext r
      simpa [rs, req, initial] using positions r
    have cells := memory (initial P) x.length req
    exact congrArg₂ Bank.mk pos cells
  rw [eq]
  exact path

end PhysicalPnp.ShellCursor.Sizing
