import PhysicalPnp.ShellCursorSizing

/-! A fixed list of polynomial parameters can initialize any named cursors.
The resulting simulator starts on a blank work tape. Each polynomial comes
from the program description, while its argument comes from the public input. -/

namespace PhysicalPnp.ShellCursor.Sizing

def withSizes [DecidableEq R] (reg : I → R) (n : ℕ) (b : Bank R A) :
    List (I × Polynomial ℕ) → Bank R A
  | [] => b
  | (i,p) :: rest =>
    let prior := withSizes reg n b rest
    {prior with pos := Function.update prior.pos (reg i) (prior.pos (reg i) + p.eval n)}

private theorem pack_sizes [DecidableEq J] [DecidableEq R] (ls : J → ℕ)
    (b : Bank R A) (reg : I → R) (n : ℕ) (req : List (I × Polynomial ℕ)) :
    withSizes (fun i => Sum.inr (reg i)) n (pack ls b) req = pack ls (withSizes reg n b req) := by
  induction req with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨i,p⟩ := item
    simp only [withSizes, ih]
    congr 1
    funext r
    cases r <;> simp [pack, Function.update_apply]

/-- Compile every execution starting with these geometry parameters and
otherwise blank work storage. Width, strides, physical site budget and readout
time can all be set in the same application. Each takes a polynomial of the
public length even when the supplied certificate is longer than the input. -/
theorem compile_with_sizes (req : List (I × Polynomial ℕ)) {R A Q : Type}
    [Fintype R] [DecidableEq R] [Fintype A] [Fintype Q]
    (reg : I → R) (P : Program R A Q) (p : Polynomial ℕ) :
    ∃ (M : Machine) (q : Polynomial ℕ), ∀ (x w : Word) (t : ℕ) (b : Bool) (out : Bank R A),
      t ≤ p.eval x.length →
      Path P x w (.inl P.start) (withSizes reg x.length (initial P) req) t (.inr b) out →
      (M.run (M.initial x w) (q.eval x.length)).control = .halt b := by
  induction req generalizing R Q p with
  | nil =>
    refine ⟨machine P, clock p, fun x w t b out ht path => ?_⟩
    exact (machine P).halt_persists _ (clock_covers p ht) (native P path)
  | cons item rest ih =>
    obtain ⟨i,f⟩ := item
    obtain ⟨d,s,safe,value⟩ := ClockProgram.polynomial_script f
    let before := prefixProgram s.code s.start (reg i) P
    let cost : Polynomial ℕ := s.ticks*(Polynomial.X+2)+p
    obtain ⟨M,q,run⟩ := ih (fun j => (Sum.inr (reg j) : Fin d ⊕ R)) before cost
    refine ⟨M,q,fun x w t b out ht path => ?_⟩
    let base := withSizes reg x.length (initial P) rest
    obtain ⟨u,hu,ready⟩ := prepare s safe (reg i) P x w base
    rw [value] at ready
    have tail := body_path s.code s.start (reg i) P x w (fun _ => 0) path
    have full := ready.join tail
    apply run x w (u+t) b (pack (fun _ => 0) out)
    · simpa [cost] using Nat.add_le_add hu ht
    · have cold : initial before = pack (fun _ => 0) (initial P) := by
        unfold initial pack
        congr 1
        funext s
        cases s <;> rfl
      rw [cold, pack_sizes]
      exact full

end PhysicalPnp.ShellCursor.Sizing
