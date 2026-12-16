import SafeFindEnvelope

/-! A fixed machine for every choice of the three clocks and programs.
Data, control and rejection are tested only for emptiness. Every
acceptance leaves the witness on the left stack, last bit first. -/
namespace SafeFind.Raw
open Stacks Trace

def output (s : Stacks.State) : Word := s.2.2.1.reverse

def Yes (x : Bits) := ∃ p : Source, x=serialize p ∧ ∃ w, Good p w

variable {prog : Cmd} {b : Bound} {S D : Schedule} {c : Machine.Table} {clock : Bound}

theorem runs_on_bits (pos : ∀ n, 0<S n)
    (runs : CleanExit prog b (findWord S D transmit c clock)) (x : Bits) :
    (Signal (machine prog b x) ↔
      ∃ p, x=serialize p ∧ (∃ w, Good p w) ∧ Calls S D c clock (Padding.pack p)) ∧
    (Signal (machine prog b x) →
      ∃ p, x=serialize p ∧ Good p (output (machine prog b x))) := by
  let f := findWord S D transmit c clock
  have act (p : Source) : machine prog b (serialize p)=([],[],result (f p)) := by
    simpa using runs p []
  have eq (p : Source) : Signal (machine prog b (serialize p)) ↔ f p≠[] := by
    rw [act]
    cases f p <;> simp [Signal,Consumed,result]
  have both : Signal (machine prog b x) → ∃ p, x=serialize p ∧ f p≠[] := by
    intro signal
    obtain ⟨p,rfl⟩ := (framing runs x).mp signal.1
    exact ⟨_,rfl,(eq p).mp signal⟩
  constructor
  · constructor
    · intro signal
      obtain ⟨p,rfl,ne⟩ := both signal
      obtain ⟨⟨w,good⟩,need⟩ := (nonempty_iff pos).mp ne
      exact ⟨_,rfl,⟨w,good⟩,(calls_iff (Padding.packed_shape good.2.1)).mpr need⟩
    · rintro ⟨p,rfl,⟨w,good⟩,calls⟩
      exact (eq p).mpr ((nonempty_iff pos).mpr
        ⟨⟨w,good⟩,(calls_iff (Padding.packed_shape good.2.1)).mp calls⟩)
  intro signal
  obtain ⟨p,rfl,ne⟩ := both signal
  obtain ⟨w,same,valid⟩ := Trace.singleton (original_checked _ p) ne
  refine ⟨p,rfl,?_⟩
  change f p=[w] at same
  simpa only [act,same,output,result,List.reverse_reverse] using valid

theorem binary (s d : Timer) (k : Bound) (c : Machine.Table) (clock : Bound) :
    ∃ program : Cmd, ∃ n : Bound,
      (∀ x, (machine program n x).1 ∈ control program) ∧
      (∀ x, Consumed (machine program n x) ↔ ∃ p : Source, x=serialize p) ∧
      (∀ x, Signal (machine program n x) →
        ∃ p, x=serialize p ∧ Good p (output (machine program n x))) ∧
      (∀ x, ¬Yes x → ¬Signal (machine program n x)) ∧
      (∀ x, Signal (machine program n x) ↔ ∃ p, x=serialize p ∧
        (∃ w, Good p w) ∧ Calls (supply s) (degree d k) c clock (Padding.pack p)) ∧
      (Guarantee (supply s) (degree d k) c clock →
        ∀ x, Signal (machine program n x) ↔ Yes x) := by
  let S := supply s
  let D := degree d k
  have pos : ∀ i, 0<S i := fun _ => Nat.succ_pos _
  obtain ⟨_,plan⟩ := original_code (search_code (reader_code transmit_code c clock)
    (supply_code s) (degree_code d k) (degree_bound d k) pos)
  obtain ⟨program,n,go⟩ := Stacks.complete plan.machine (original_checked _)
  have exactRun := runs_on_bits (S:=S) (D:=D) pos go
  have yes (x : Bits) (accept : Signal (machine program n x)) : Yes x := by
    obtain ⟨p,rfl,good⟩ := (exactRun x).2 accept
    exact ⟨p,rfl,_,good⟩
  refine ⟨program,n,control_closed _ _,framing go,fun x => (exactRun x).2,
    fun x => mt (yes x),fun x => (exactRun x).1,?_⟩
  intro service x
  refine ⟨yes x,?_⟩
  rintro ⟨p,rfl,w,good⟩
  exact (exactRun _).1.mpr ⟨p,rfl,⟨w,good⟩,fun _ h r g _ =>
    service _ (Padding.packed_shape good.2.1) h r g⟩

#print axioms binary
end SafeFind.Raw
