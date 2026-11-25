import PhysicalPnp.ShellCursorParameters

/-! A native loop for a public family of point tests. Two cursor positions
hold the current integer address and the number of points. A finite named
subroutine reads the raw input and returns a threshold bit. In this reusable
interface it restores the initial cursor bank, permitting immediate reuse.
The ordinary tape compiler constructs the limit from the input length. -/
namespace PhysicalPnp.RobustGridSampler.Native

open ShellCursor

abbrev Port (R : Type) := Fin 2 ⊕ R
def indexPort : Port R := .inl 0
def limitPort : Port R := .inl 1

inductive Mode (Q : Type) where
  | guard | call (q : Q) | advance
  deriving Fintype

private def resume : Q⊕Bool→Mode Q⊕Bool
  | .inl q=>.inl (.call q)
  | .inr true=>.inr true
  | .inr false=>.inl .advance

def driver (P : Program (Port R) A Q) : Program (Port R) A (Mode Q) where
  start:=.guard
  blank:=P.blank
  select q:=match q with | .call q=>P.select q | _=>indexPort
  act q v:=match q with
    | .guard=>⟨v.work,.stay,if v.here limitPort then .inr false else .inl (.call P.start)⟩
    | .call q=>let a:=P.act q v;⟨a.write,a.move,resume a.next⟩
    | .advance=>⟨v.work,.right,.inl .guard⟩

def bank [DecidableEq R] (P : Program (Port R) A Q) (j N : ℕ) : Bank (Port R) A :=
  ⟨Function.update (Function.update (fun _=>0) limitPort N) indexPort j,fun _=>P.blank⟩

private theorem lift_path [DecidableEq R] (P : Program (Port R) A Q) {x w : Word} {u v : Q⊕Bool}
    {b c : Bank (Port R) A} {t : ℕ} (path : Path P x w u b t v c) : Path (driver P) x w (resume u) b t (resume v) c := by
  induction path with
  | nil=>exact .nil _ _
  | step h ih=>exact .step ih

private theorem check_step [DecidableEq R] (P : Program (Port R) A Q) (x w : Word) (j N : ℕ) :
    step (driver P) x w .guard (bank P j N)=
      (if j=N then .inr false else .inl (.call P.start),bank P j N) := by
  have dif : (limitPort : Port R)≠indexPort:=by simp [limitPort,indexPort]
  simp [step,driver,view,bank,store,advance,Function.update_of_ne dif,Function.update_idem]

private theorem increment [DecidableEq R] (P : Program (Port R) A Q) (x w : Word) (j N : ℕ) :
    step (driver P) x w .advance (bank P j N)=(.inl .guard,bank P (j+1) N) := by
  simp [step,driver,view,bank,store,advance,Function.update_idem]

def tailBit (test : Fin N→Bool) (j : ℕ) : Bool := decide (∃i : Fin N,j ≤ i.val ∧ test i=true)

private theorem tail_end (test : Fin N→Bool) : tailBit test N=false := by
  apply decide_eq_false
  rintro ⟨i,ge,_⟩;omega

private theorem tail_succ (test : Fin N→Bool) (j : ℕ) (h : j<N) :
    tailBit test j=(test ⟨j,h⟩ || tailBit test (j+1)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [tailBit,decide_eq_true_eq,Bool.or_eq_true]
  constructor
  · rintro ⟨i,ge,hit⟩
    by_cases eq:i.val=j
    · exact .inl ((show i=⟨j,h⟩ from Fin.ext eq) ▸ hit)
    · exact .inr ⟨i,by omega,hit⟩
  · rintro (now|⟨i,ge,hit⟩)
    · exact ⟨⟨j,h⟩,le_refl _,now⟩
    · exact ⟨i,by omega,hit⟩

/-- Actual bounded run of the finite program, including early success,
advancing one cursor square per rejected point, and the final end test. -/
theorem scan_path [DecidableEq R] (P : Program (Port R) A Q) (x : Word) (N T : ℕ) (test : Fin N→Bool)
    (works : ∀i,∃t≤T,Path P x [] (.inl P.start) (bank P i.val N) t (.inr (test i)) (bank P i.val N)) :
    ∀rest j,j+rest=N→∃u≤rest*(T+2)+1,∃out,
      Path (driver P) x [] (.inl .guard) (bank P j N) u (.inr (tailBit test j)) out := by
  intro rest
  induction rest with
  | zero=>
    intro j eq
    have same : j=N:=by omega
    subst j
    refine ⟨1,by simp,bank P N N,?_⟩
    rw [tail_end];apply Path.step;rw [check_step,if_pos rfl];exact .nil _ _
  | succ rest ih=>
    intro j eq
    have before : j<N:=by omega
    have enter : Path (driver P) x [] (.inl .guard) (bank P j N) 1 (.inl (.call P.start)) (bank P j N) := by
      apply Path.step;rw [check_step,if_neg before.ne];exact .nil _ _
    obtain ⟨t,leT,call⟩:=works ⟨j,before⟩
    have body:=enter.join (lift_path P call)
    rw [tail_succ test j before]
    cases bit:test ⟨j,before⟩ with
    | true=>
      simp only [bit,resume,Bool.true_or] at body ⊢
      refine ⟨_,?_,_,body⟩;rw [Nat.succ_mul];omega
    | false=>
      simp only [bit,resume,Bool.false_or] at body ⊢
      obtain ⟨u,leU,out,done_⟩:=ih (j+1) (by omega)
      have inc : Path (driver P) x [] (.inl .advance) (bank P j N) 1 (.inl .guard) (bank P (j+1) N) := by
        apply Path.step;rw [increment];exact .nil _ _
      refine ⟨_,?_,out,(body.join inc).join done_⟩;rw [Nat.succ_mul];omega

/-- This is a pointwise machine contract. A single finite program and a
polynomial clock serve every file and ordinal. No global search verdict
or per-input circuit is included in this premise. -/
def Clean [DecidableEq R] (P : Program (Port R) A Q) (count time : Polynomial ℕ)
    (test : (x : Word)→Fin (count.eval x.length)→Bool) : Prop :=
  ∀x i,∃t≤time.eval x.length,Path P x [] (.inl P.start) (bank P i.val (count.eval x.length))
    t (.inr (test x i)) (bank P i.val (count.eval x.length))

/-- Compile the full search to the project's ordinary deterministic single-head
machine, including construction of the polynomial count on initially blank
work tape. The cursor program's clock is `count*(time+2)+1`. -/
theorem ordinary [Fintype R] [DecidableEq R] [Fintype A] [Fintype Q] (P : Program (Port R) A Q)
    (count time : Polynomial ℕ) (test : (x : Word)→Fin (count.eval x.length)→Bool) (clean : Clean P count time test)
    (L : Language) (reply : ∀x,L x=true ↔ ∃i,test x i=true) : InP L := by
  let positions (r : Port R) : Polynomial ℕ := if r=limitPort then count else 0
  obtain ⟨M,clock,native_⟩:=Sizing.compile_parameters positions (driver P) (count*(time+2)+1)
  refine ⟨M,clock,fun x=>?_⟩
  let N:=count.eval x.length
  obtain ⟨u,budget,out,path⟩:=scan_path P x N (time.eval x.length) (test x) (clean x) N 0 (by simp)
  have answer : tailBit (test x) 0=L x := by apply Bool.eq_iff_iff.mpr;simpa [tailBit] using (reply x).symm
  rw [answer] at path
  have cells : (⟨fun r=>(positions r).eval x.length,fun _=>(driver P).blank⟩ : Bank (Port R) A)=bank P 0 N := by
    apply congrArg₂ Bank.mk _ rfl
    funext r
    by_cases limit:r=limitPort
    · subst r;simp [positions,bank,limitPort,indexPort,N]
    · by_cases idx:r=indexPort
      · subst r;simp [positions,bank,limit]
      · simp [positions,bank,limit,idx,Function.update_of_ne]
  apply native_ x [] u (L x) out (by simpa [N] using budget)
  rw [cells];exact path

end PhysicalPnp.RobustGridSampler.Native
