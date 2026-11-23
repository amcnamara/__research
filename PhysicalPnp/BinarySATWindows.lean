import PhysicalPnp.BinarySATCursors

/-! Each cursor reads a two-symbol window and advances zero, one or two squares.
Two ordinary cursor instructions implement one window instruction. -/
namespace PhysicalPnp.BinarySATWindows

open BinarySATCursors (Streams)
inductive Stride | stay | one | two deriving DecidableEq, Fintype
abbrev Change (R : Type) := R → R × Stride

inductive Action (R Q : Type)
  | stop (b : Bool)
  | next (q : Q) (f : Change R)

structure Program (R Q : Type) where
  start : Q
  act : Q → (R → Mark × Mark) → Action R Q

def window (xs : List Mark) := (xs.headD .blank, xs.tail.headD .blank)
def shift (xs : List Mark) : Stride → List Mark | .stay => xs | .one => xs.tail | .two => xs.tail.tail
def update (f : Change R) (s : Streams R) (r : R) := shift (s (f r).1) (f r).2

inductive Runs (P : Program R Q) : Q → Streams R → ℕ → Bool → Prop where
  | halt {q s b} : P.act q (window ∘ s) = .stop b → Runs P q s 1 b
  | next {q s q' f t b} : P.act q (window ∘ s) = .next q' f →
      Runs P q' (update f s) t b → Runs P q s (t+1) b

private abbrev Mode (R Q : Type) := Option (Q ⊕ Q × Change R)

private def pair (s : Streams R) (r : R × Bool) := if r.2 then (s r.1).tail else s r.1

private def core (P : Program R Q) : BinarySATCursors.Program (R × Bool) (Mode R Q) where
  start := none
  act
    | none, _ => .next (some (.inl P.start)) (fun t => (t,t.2))
    | some (.inr (q,f)), _ => .next (some (.inl q)) (fun t => (t,decide ((f t.1).2 = .two)))
    | some (.inl q), h => match P.act q (fun r => (h (r,false),h (r,true))) with
      | .stop b => .stop b
      | .next q' f => .next (some (.inr (q',f))) (fun t => (((f t.1).1,t.2),decide ((f t.1).2 ≠ .stay)))

private theorem simulation (P : Program R Q) {q : Q} {s : Streams R} {t : ℕ} {b : Bool} (h : Runs P q s t b) :
    BinarySATCursors.Runs (core P) (some (.inl q)) (pair s) (2*t-1) b := by
  induction h with
  | @halt q s b h =>
    apply BinarySATCursors.Runs.halt
    change (match P.act q (window ∘ s) with | .stop b => _ | .next q' f => _) = _
    rw [h]
  | @next q s q' f t b h more ih =>
    have pos : 0<t := by cases more <;> omega
    rw [show 2*(t+1)-1=(2*t-1+1)+1 by omega]
    apply BinarySATCursors.Runs.next
    · change (match P.act q (window ∘ s) with | .stop b => _ | .next q' f => _) = _
      rw [h]
    apply BinarySATCursors.Runs.next rfl
    convert ih using 2
    funext rp
    rcases rp with ⟨r,b⟩
    cases b <;> cases h : (f r).2 <;> simp [BinarySATCursors.update,pair,update,shift,h]

noncomputable def machine [Fintype R] [DecidableEq R] [Fintype Q] (P : Program R Q) := BinarySATCursors.machine (core P)

theorem runs [Fintype R] [DecidableEq R] [Fintype Q] (P : Program R Q) (x w : Word) {t : ℕ} {b : Bool}
    (h : Runs P P.start (fun _ => BinarySATCursors.raw x w) t b) :
    ((machine P).run ((machine P).initial x w) (2*(2*t)*(x.length+w.length+2))).control = .halt b := by
  apply BinarySATCursors.runs
  have pos : 0<t := by cases h <;> omega
  rw [show 2*t=(2*t-1)+1 by omega]
  exact .next rfl (simulation P h)

end PhysicalPnp.BinarySATWindows
