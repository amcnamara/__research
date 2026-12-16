import SafeFindListsOnTape

namespace SafeFind
open Stacks

variable {A B : Type} [Wire A] [Wire B] {f : A → B} {fee : A → ℕ}

theorem Prim.machine (h : Prim f) : Has f := by
  cases h with
  | same => exact Has.same
  | left => exact Has.left
  | right => exact Has.right
  | plus => exact Has.plus
  | times => exact Has.times
  | minus => exact Has.minus
  | lt => exact Has.lt
  | le => exact Has.le
  | eq => exact Has.eq
  | equal => exact Has.equal
  | neg => exact Has.neg
  | both => exact Has.both
  | either => exact Has.either
  | length => exact Has.length
  | take => exact Has.take
  | get => exact Has.get
  | cons => exact Has.cons
  | tail => exact Has.tail
  | append => exact Has.append
  | flat => exact Has.flat
  | range => exact Has.range

theorem Plan.machine (h : Plan f fee) : Has f := by
  induction h with
  | base c => exact c.machine
  | lit => exact Has.lit
  | pair _ _ u v => exact u.pair v
  | seq _ _ u v => exact u.seq v
  | test _ _ _ u v w => exact u.test v w
  | batch _ u => exact Has.batch u
  | loop _ _ _ fit u v w => exact Has.loop u v w fit

namespace Stacks

def machine (p : Cmd) (n : Bound) (w : Bits) := run (n.eval w.length) ([p],w,[],[])

theorem control_closed (p : Cmd) (n : Bound) (w : Bits) :
    (machine p n w).1 ∈ control p := finite ..

/-- One fixed finite bit program and a clock in *encoded input
bits*. The clock includes its entire run, not only the subroutine
for which a service guarantee is assumed. -/
theorem compile (h : Prog f) :
    ∃ p : Cmd, ∃ n : Bound, ∀ x, machine p n (serialize x)=([],serialize (f x),[],[]) := by
  obtain ⟨t,u⟩ := h
  obtain ⟨p,n,g⟩ := u.machine
  refine ⟨p,n,?_⟩
  intro x
  simpa only [machine,List.append_nil] using ((g x [] [] []).slow (n.mono (inputBound x))).done

#print axioms compile
end Stacks
end SafeFind
