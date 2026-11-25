import PhysicalPnp.RingTapeColumnsMachine

/-! Execute a finite cursor graph with materialized register and output
arrays. Each data structure decodes to the bank of the proved tape model.
This lets small machine regressions run without retaining a chain of
function updates from every previous instruction. -/
namespace PhysicalPnp.RingTape.Inspect
open HistoryWriter Stream

structure State (d : ℕ) where
  ptr : Vector ℕ d
  written : Array Bool

def State.bank (s : State d) (index : R→Fin d) : Bank R := ⟨fun r=>s.ptr.get (index r),s.written.toList⟩

def step (index : R→Fin d) (x : Word) (s : State d) : Op R K→K×State d
  | .emit bit q => (q,{s with written:=s.written.push bit})
  | .point r f =>
    let v := s.ptr.get (index r)
    let here : View R := ⟨layout x [] v,fun j=>decide (v<j.elim s.written.size (fun a=>s.ptr.get (index a)))⟩
    match f here with
    | .stay q => (q,s)
    | .bump q => (q,{s with ptr:=s.ptr.set (index r) (v+1)})
    | .reset q => (q,{s with ptr:=s.ptr.set (index r) 0})

theorem step_eq [DecidableEq R] (index : R→Fin d) (inj : Function.Injective index)
    (x : Word) (s : State d) (op : Op R K) :
    ((step index x s op).1, (step index x s op).2.bank index)=next x (s.bank index) op := by
  cases op with
  | emit bit q => simp [step,next,State.bank,push]
  | point r f =>
    have here : (⟨layout x [] (s.ptr.get (index r)),fun j=>decide ((s.ptr.get (index r))<
        j.elim s.written.size (fun a=>s.ptr.get (index a)))⟩ : View R)=view x (s.bank index) r := by
      congr 1;funext j;cases j <;> simp [State.bank,view,at_]
    have update (v : ℕ) : (State.mk (s.ptr.set (index r) v) s.written).bank index=Stream.set (s.bank index) r v := by
      apply bank_eq
      · intro a
        by_cases eq : a=r
        · subst a;simp [State.bank,Vector.get,Stream.set]
        · have ne : (index r).val≠(index a).val := fun h=>eq (inj (Fin.ext h)).symm
          simp [State.bank,Vector.get,Stream.set,Function.update_of_ne eq,ne]
      · rfl
    simp only [step,here,next]
    cases f (view x (s.bank index) r) <;> first | rfl | exact Prod.ext rfl (update _)

def run (index : R→Fin d) (g : Graph R Q) (x : Word) : ℕ→Option Q→State d→State d
  | 0,_,s => s
  | _+1,none,s => s
  | n+1,some q,s => let (p,t):=step index x s (g q);run index g x n p t

theorem run_eq [DecidableEq R] (index : R→Fin d) (inj : Function.Injective index)
    (g : Graph R Q) (x : Word) (n : ℕ) (q : Option Q) (s : State d) :
    (run index g x n q s).bank index=(eval g x n q (s.bank index)).2 := by
  induction n generalizing q s with
  | zero => rfl
  | succ n ih =>
    cases q with
    | none => rfl
    | some q =>
      have h := step_eq index inj x s (g q)
      simp only [run,eval,ih,←h]

private theorem after {R : Type} [DecidableEq R] {g : Graph R Q} {x : Word} {q p : Option Q} {b c : Bank R}
    {t : ℕ} (h : Path g x q b t p c) (k : ℕ) : eval g x (t+k) q b=eval g x k p c := by
  induction h with
  | nil => simp
  | step h ih => simpa only [Nat.succ_add,eval] using ih

def inspect [DecidableEq R] (index : R→Fin d) (a : Program R) (x : Word) : Word :=
  (run index a.code x (a.clock.eval x.length) a.entry ⟨Vector.replicate d 0,#[]⟩).written.toList

theorem inspect_eq [DecidableEq R] (index : R→Fin d) (inj : Function.Injective index)
    (a : Program R) (x : Word) : inspect index a x=(a.run x (zero R)).out := by
  let init : State d := ⟨Vector.replicate d 0,#[]⟩
  have initial : init.bank index=zero R := by
    apply bank_eq
    · intro r;simp [init,State.bank,Vector.get,zero]
    · rfl
  have h := run_eq index inj a.code x (a.clock.eval x.length) a.entry init
  obtain ⟨t,ht,path⟩:=a.executes x (zero R)
  have padded:=after path (a.clock.eval x.length-t)
  rw [Nat.add_sub_of_le ht] at padded
  have stopped (k : ℕ) : eval a.code x k none (a.run x (zero R))=(none,a.run x (zero R)) := by cases k <;> rfl
  rw [initial,padded,stopped] at h
  exact congrArg Bank.out h

end PhysicalPnp.RingTape.Inspect
