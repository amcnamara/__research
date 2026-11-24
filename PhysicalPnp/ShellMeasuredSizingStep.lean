import PhysicalPnp.ShellCursorUniform

/-! Interpret an existing polynomial clock script against a measured unary
cursor. The counter tests cursor coincidence and every reset uses single-square
left moves. The application receives the original raw input and scratch. -/
namespace PhysicalPnp.ShellCursor.Measured
open ClockProgram (Op Script)
open private layout_delimiter from PhysicalPnp.UnaryClock
open private label within body_store projectView from PhysicalPnp.ShellCursorSizing

/-- Reuse the delimiter-based finite control, replacing its counter sensor
with equality to a fixed cursor. Raw symbols pass through to the continuation. -/
def oneProgram (code : K → Op I (Option K)) (entry : Option K) (src dst : R)
    (P : Program R A Q) : Program (I ⊕ R) A (Sizing.Mode I K Q) :=
  let core := Sizing.prefixProgram code entry dst P
  {core with act := fun q v=>match q with
    | .count _ => core.act q {v with raw:=if v.here (.inr src) then .delimiter else .blank}
    | _ => core.act q v}

theorem one_body [DecidableEq I] [DecidableEq R] (code : K → Op I (Option K))
    (entry : Option K) (src dst : R) (P : Program R A Q) (x w : Word) (ls : I→ℕ)
    {q z : Q⊕Bool} {a b : Bank R A} {t : ℕ} (h : Path P x w q a t z b) :
    Path (oneProgram code entry src dst P) x w (within q) (Sizing.pack ls a) t
      (within z) (Sizing.pack ls b) := by
  induction h with
  | nil=>exact .nil _ _
  | @step q b t z c _ ih=>
    apply Path.step
    let act:=P.act q (view x w b (P.select q))
    change Path _ _ _ (within act.next) (store (Sizing.pack ls b) (.inr (P.select q))
      ⟨act.write,act.move,within act.next⟩) _ _ _
    rw [body_store ls b (P.select q) act (within act.next)]
    exact ih

private def quiet (P : Program R A Q) : Program R A Q :=
  {P with act:=fun _ v=>⟨v.work,.stay,.inr false⟩}

private theorem synthetic (m j : ℕ) :
    layout (List.replicate m false) [] j=.delimiter ↔ j=m := by
  rw [layout_delimiter,List.length_replicate]
  exact_mod_cast Iff.rfl

private theorem before_step [DecidableEq I] [DecidableEq R] (code : K → Op I (Option K))
    (entry : Option K) (src dst : R) (separate : src≠dst) (P : Program R A Q)
    (x w : Word) (m : ℕ) (b : Bank (I⊕R) A) (fixed : b.pos (.inr src)=m)
    (q : Sizing.Mode I K Q) (before : ∀state,q≠.body state) :
    let v:=step (Sizing.prefixProgram code entry dst (quiet P)) (List.replicate m false) [] q b
    step (oneProgram code entry src dst P) x w q b=v ∧ v.2.pos (.inr src)=m := by
  cases q with
  | body q=>exact (before q rfl).elim
  | reset i next=>
    simp only [step,oneProgram,Sizing.prefixProgram,view]
    constructor
    · rfl
    · simp [store,Function.update_of_ne,fixed]
  | count q=>
    cases op:code q with
    | emit k=>
      simp [step,oneProgram,Sizing.prefixProgram,op,view,store,Function.update_of_ne,
        separate,fixed,quiet]
    | count i next last=>
      by_cases equal:b.pos (.inl i)=m
      · simp [step,oneProgram,Sizing.prefixProgram,op,view,synthetic,fixed,equal,store,Function.update_of_ne,quiet]
      · simp [step,oneProgram,Sizing.prefixProgram,op,view,synthetic,fixed,equal,store,Function.update_of_ne,quiet]

private theorem no_return [DecidableEq R] {P : Program R A Q} {x w : Word} {b c : Bank R A}
    {v : Bool} {q : Q} {t : ℕ} (impossible : Path P x w (.inr v) b t (.inl q) c) : False := by
  cases impossible

private theorem transfer [DecidableEq I] [DecidableEq R] (code : K → Op I (Option K))
    (entry : Option K) (src dst : R) (separate : src≠dst) (P : Program R A Q) (x w : Word)
    (m : ℕ) {q z : Sizing.Mode I K Q ⊕ Bool} {a b : Bank (I⊕R) A} {t : ℕ}
    (h : Path (Sizing.prefixProgram code entry dst (quiet P)) (List.replicate m false) [] q a t z b)
    (fixed : a.pos (.inr src)=m) (last : ∃q,z=.inl q) :
    Path (oneProgram code entry src dst P) x w q a t z b := by
  induction h with
  | nil=>exact .nil _ _
  | @step q a t z b rest ih=>
    by_cases entered : ∃q',q=.body q'
    · obtain ⟨q',rfl⟩:=entered
      obtain ⟨stop,rfl⟩:=last
      exact (no_return (P:=Sizing.prefixProgram code entry dst (quiet P)) (v:=false) rest).elim
    · have eq:=before_step code entry src dst separate P x w m a fixed q (fun state h=>entered ⟨state,h⟩)
      apply Path.step
      rw [eq.1]
      exact ih eq.2 last

/-- An executable script increments the destination by its polynomial in
the *initial source position*. The two cursors may occupy the same square. -/
theorem one_prepare [DecidableEq I] [DecidableEq R] (s : Script I) (safe : s.Safe)
    (src dst : R) (separate : src≠dst) (P : Program R A Q) (x w : Word) (base : Bank R A) :
    let m:=base.pos src
    ∃u ≤ s.ticks.eval m*(m+2), Path (oneProgram s.code s.start src dst P) x w
      (.inl (oneProgram s.code s.start src dst P).start) (Sizing.pack (fun _=>0) base)
      u (.inl (.body P.start)) (Sizing.pack (fun _=>0) {base with
        pos:=Function.update base.pos dst (base.pos dst+s.output.eval m)}) := by
  let m:=base.pos src
  obtain ⟨u,hu,run⟩:=Sizing.prepare s safe dst (quiet P) (List.replicate m false) [] base
  simp only [List.length_replicate] at hu run
  exact ⟨u,hu,transfer s.code s.start src dst separate P x w m run rfl ⟨_,rfl⟩⟩

end PhysicalPnp.ShellCursor.Measured
