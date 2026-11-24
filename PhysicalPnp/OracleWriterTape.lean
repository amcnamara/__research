import PhysicalPnp.MachineReduction

/-! Tape facts for handing a native writer's decoded word to a serial query
port. A silent computation consumes one unit of fuel per transition and leaves
the remainder available to the following probe. -/

namespace PhysicalPnp.OracleWriter

open MachineReduction
open private first_halt delimiter from PhysicalPnp.MachineReduction

theorem first_fresh (E : Machine) (out : Symbol E.workSymbols → Mark) (x y : Word)
    (u : ℕ) (a : Bool) (halt : (E.run (E.initial x []) u).control=.halt a)
    (fresh : Fresh E out y (E.run (E.initial x []) u)) :
    ∃k≤u,(E.run (E.initial x []) k).control=.halt a ∧ Fresh E out y (E.run (E.initial x []) k) ∧
      ∀j<k,∃q,(E.run (E.initial x []) j).control=.live q := by
  obtain ⟨k,ku,e,prior⟩ := first_halt E (E.initial x []) u halt
  exact ⟨k,ku,e ▸ halt,e ▸ fresh,prior⟩

theorem decoded_bit {A : Type*} (out : A→Mark) (tape : ℤ→A) (y : Word)
    (clean : out ∘ tape=layout y []) (k : ℕ) (small : k<y.length) :
    out (tape (k:ℤ)) = .bit y[k] := by
  have eq := congrFun clean (k:ℤ)
  have size : k<(y.map Mark.bit).length := by simpa
  simpa [layout,List.getElem?_append_left size,small] using eq

theorem decoded_end {A : Type*} (out : A→Mark) (tape : ℤ→A) (y : Word)
    (clean : out ∘ tape=layout y []) : out (tape (y.length:ℤ))=.delimiter :=
  (congrFun clean _).trans (delimiter y)

theorem next_buffer (y : Word) (k : ℕ) (small : k<y.length) :
    (y.take (k+1)).reverse=y[k]::(y.take k).reverse := by
  rw [List.take_succ_eq_append_getElem small]
  simp

/-- Discard a contiguous prefix of silent ticks without needing the oracle or
knowing how much clock remains after it. -/
theorem silent_prefix {S R : Type*} (observe : ℕ→S→R) (state : ℕ→S) (k : ℕ)
    (silent : ∀j<k,∀d,observe (d+1) (state j)=observe d (state (j+1))) (d : ℕ) :
    observe (k+d) (state 0)=observe d (state k) := by
  induction k generalizing d with
  | zero=>simp
  | succ k ih=>
    rw [show k+1+d=k+(d+1) by omega,ih (fun j h=>silent j (by omega))]
    exact silent k (Nat.lt_succ_self _) d

/-- The clock includes preparation, one serial transfer per emitted bit,
and the single reply. -/
noncomputable def clock (p : Polynomial ℕ) : Polynomial ℕ := p+p+Polynomial.X+1

theorem clock_eval (p : Polynomial ℕ) (n : ℕ) : (clock p).eval n=p.eval n+p.eval n+n+1 := by
  simp [clock]

theorem clock_fits (E : Machine) (out : Symbol E.workSymbols → Mark) (p : Polynomial ℕ)
    (blank : out (.inl .blank)=.blank) (x y : Word) (u : ℕ) (bound : u≤p.eval x.length)
    (fresh : Fresh E out y (E.run (E.initial x []) u)) :
    u+y.length+1≤(clock p).eval x.length := by
  have len := MachineReduction.output_length E out blank x y u fresh
  rw [clock_eval]
  omega

end PhysicalPnp.OracleWriter
