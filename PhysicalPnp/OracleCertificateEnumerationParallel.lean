import PhysicalPnp.OracleCertificateEnumerationStack

/-! A finite-control instruction may inspect all stack tops, optionally
remove one symbol per track, and then optionally push one. Three scans
of the fixed register list implement the instruction. -/
namespace PhysicalPnp.OracleCertificateEnumeration.Parallel

open Stack (Bank)

structure Edit (A : Type) where
  drop : Bool
  push : Option A
  deriving Fintype

def Edit.before (e : Edit A) (s : List A) := if e.drop then s.tail else s
def Edit.after (e : Edit A) (s : List A) := e.push.elim s (fun a=>a::s)
def Edit.apply (e : Edit A) (s : List A) := e.after (e.before s)

def keep : Edit A := ⟨false,none⟩
def pop : Edit A := ⟨true,none⟩
def push (a : A) : Edit A := ⟨false,some a⟩
def put (a : A) : Edit A := ⟨true,some a⟩

def tops (b : Bank R A) := fun r => (b r).head?

abbrev Program (R A Q Z : Type) := Q → (R → Option A) → (Q ⊕ Z) × (R → Edit A)
abbrev Graph (R A Q : Type) := Program R A Q Bool

def next (G : Program R A Q Z) (q : Q) (b : Bank R A) :
    (Q ⊕ Z) × Bank R A :=
  let k := G q (tops b)
  (k.1,fun r => (k.2 r).apply (b r))

inductive Path (G : Program R A Q Z) : (Q ⊕ Z) → Bank R A → ℕ → (Q ⊕ Z) → Bank R A → Prop
  | nil (q b) : Path G q b 0 q b
  | step {q b t last out} : Path G (next G q b).1 (next G q b).2 t last out →
      Path G (.inl q) b (t+1) last out

theorem Path.join {G : Program R A Q Z} {p q r : Q ⊕ Z} {a b c : Bank R A} {s t : ℕ}
    (first : Path G p a s q b) (second : Path G q b t r c) : Path G p a (s+t) r c := by
  induction first with
  | nil => simpa using second
  | @step q b u z out _ ih => rw [show (u+1)+t=(u+t)+1 by omega]; exact .step (ih second)

inductive Mode (R A Q Z : Type) where
  | scan (q : Q) (todo : Finset R) (found : R → Option A)
  | erase (out : Q ⊕ Z) (edits : R → Edit A) (todo : Finset R)
  | fill (out : Q ⊕ Z) (edits : R → Edit A) (todo : Finset R)

noncomputable instance [Fintype R] [Fintype Q] [Fintype A] [Fintype Z] :
    Fintype (Mode R A Q Z) := by
  classical
  exact Fintype.ofEquiv ((Q × Finset R × (R → Option A)) ⊕
    (Bool × (Q ⊕ Z) × (R → Edit A) × Finset R))
    ⟨fun x => match x with
      | .inl (q,s,f) => .scan q s f
      | .inr (false,k,e,s) => .erase k e s
      | .inr (true,k,e,s) => .fill k e s,
     fun v => match v with
      | .scan q s f => .inl (q,s,f)
      | .erase k e s => .inr (false,k,e,s)
      | .fill k e s => .inr (true,k,e,s),
     by rintro (⟨_,_,_⟩|⟨(_|_),_,_,_⟩) <;> rfl,by rintro (_|_|_) <;> rfl⟩

def label [Fintype R] : Q ⊕ Z → Mode R A Q Z ⊕ Z
  | .inl q => .inl (.scan q Finset.univ (fun _=>none))
  | .inr z => .inr z

private noncomputable def pick (s : Finset R) (h : s.Nonempty) : R := s.toList.head (by simpa using h.ne_empty)
private theorem in_pick (s : Finset R) (h : s.Nonempty) : pick s h ∈ s :=
  Finset.mem_toList.mp (List.head_mem _)

noncomputable def code [Fintype R] [DecidableEq R] (dummy : R) (G : Program R A Q Z) :
    Stack.Program R A (Mode R A Q Z) Z
  | .scan q s f => if h : s.Nonempty then
      let r := pick s h
      ⟨r,fun top => (.keep,.inl (.scan q (s.erase r) (Function.update f r top)))⟩
    else
      let (k,e) := G q f
      ⟨dummy,fun _ => (.keep,.inl (.erase k e Finset.univ))⟩
  | .erase k e s => if h : s.Nonempty then
      let r := pick s h
      ⟨r,fun _ => (if (e r).drop then .drop else .keep,.inl (.erase k e (s.erase r)))⟩
    else ⟨dummy,fun _ => (.keep,.inl (.fill k e Finset.univ))⟩
  | .fill k e s => if h : s.Nonempty then
      let r := pick s h
      ⟨r,fun _ => ((e r).push.elim .keep Stack.Edit.push,.inl (.fill k e (s.erase r)))⟩
    else ⟨dummy,fun _=> (.keep,label k)⟩

private def pending [DecidableEq R] (s : Finset R) (before after : R → A) (r : R) :=
  if r∈s then before r else after r

private theorem update_pending [DecidableEq R] (s : Finset R) (a b : R→A) (i : R) :
    Function.update (pending s a b) i (b i) = pending (s.erase i) a b := by
  funext j
  by_cases h : j=i <;> simp [pending,Function.update_apply,h]

@[simp] private theorem empty_pending [DecidableEq R] (a b : R → A) : pending ∅ a b=b := by funext i; simp [pending]
@[simp] private theorem full_pending [Fintype R] [DecidableEq R] (a b : R → A) : pending Finset.univ a b=a := by funext i; simp [pending]

section Runs
variable [Fintype R] [DecidableEq R] (dummy : R) (G : Program R A Q Z)

private theorem gather (q : Q) (b : Bank R A) (s : Finset R) (old : R→Option A) :
    Stack.Path (code dummy G) (.inl (.scan q s (pending s old (tops b)))) b (s.card+1)
      (.inl (.erase (G q (tops b)).1 (G q (tops b)).2 Finset.univ)) b := by
  by_cases h : s.Nonempty
  · let r := pick s h
    have mem := in_pick s h
    have smaller : (s.erase r).card < s.card := Finset.card_erase_lt_of_mem mem
    have step := gather q b (s.erase r) old
    rw [show s.card+1=((s.erase r).card+1)+1 by rw [Finset.card_erase_of_mem mem]; omega]
    apply Stack.Path.step
    have lookup : (b r).head?=tops b r := rfl
    simpa only [Stack.next,code,dif_pos h,show pick s h=r from rfl,Stack.Edit.apply,Function.update_eq_self,
      lookup,update_pending] using step
  · have es := Finset.not_nonempty_iff_eq_empty.mp h
    subst s
    apply Stack.Path.step
    simpa [code,Stack.next,pending,Stack.Edit.apply] using
      (Stack.Path.nil (G:=code dummy G) (.inl (.erase (G q (tops b)).1 (G q (tops b)).2 Finset.univ)) b)
termination_by s.card

private theorem clear (k : Q ⊕ Z) (e : R → Edit A) (b : Bank R A) (s : Finset R) :
    let done_ := fun r => (e r).before (b r)
    Stack.Path (code dummy G) (.inl (.erase k e s)) (pending s b done_) (s.card+1)
      (.inl (.fill k e Finset.univ)) done_ := by
  dsimp only
  by_cases h : s.Nonempty
  · let r := pick s h
    have mem := in_pick s h
    have smaller : (s.erase r).card < s.card := Finset.card_erase_lt_of_mem mem
    have step := clear k e b (s.erase r)
    rw [show s.card+1=((s.erase r).card+1)+1 by rw [Finset.card_erase_of_mem mem]; omega]
    apply Stack.Path.step
    have upd : (if (e r).drop then (Stack.Edit.drop : Stack.Edit A) else .keep).apply
        (pending s b (fun i=>(e i).before (b i)) r)=(e r).before (b r) := by
      cases bit : (e r).drop <;> simp [pending,r,mem,bit,Edit.before,Stack.Edit.apply]
    simpa only [Stack.next,code,dif_pos h,show pick s h=r from rfl,upd,update_pending] using step
  · have es := Finset.not_nonempty_iff_eq_empty.mp h
    subst s
    apply Stack.Path.step
    simpa [Stack.next,code,pending,Stack.Edit.apply] using
      (Stack.Path.nil (G:=code dummy G) (.inl (.fill k e Finset.univ)) (fun r=>(e r).before (b r)))
termination_by s.card

private theorem fill (k : Q ⊕ Z) (e : R → Edit A) (b : Bank R A) (s : Finset R) :
    let done_ := fun r => (e r).after (b r)
    Stack.Path (code dummy G) (.inl (.fill k e s)) (pending s b done_) (s.card+1) (label k) done_ := by
  dsimp only
  by_cases h : s.Nonempty
  · let r := pick s h
    have mem := in_pick s h
    have smaller : (s.erase r).card < s.card := Finset.card_erase_lt_of_mem mem
    have step := fill k e b (s.erase r)
    rw [show s.card+1=((s.erase r).card+1)+1 by rw [Finset.card_erase_of_mem mem]; omega]
    apply Stack.Path.step
    have upd : ((e r).push.elim .keep Stack.Edit.push).apply
        (pending s b (fun i=>(e i).after (b i)) r)=(e r).after (b r) := by
      cases bit : (e r).push <;> simp [pending,r,mem,bit,Edit.after,Stack.Edit.apply]
    simpa only [Stack.next,code,dif_pos h,show pick s h=r from rfl,upd,update_pending] using step
  · have es := Finset.not_nonempty_iff_eq_empty.mp h
    subst s
    apply Stack.Path.step
    simpa [Stack.next,code,pending,Stack.Edit.apply] using
      (Stack.Path.nil (G:=code dummy G) (label k) (fun r=>(e r).after (b r)))
termination_by s.card

theorem transfer {p q : Q ⊕ Z} {a b : Bank R A} {t : ℕ} (h : Path G p a t q b) :
    Stack.Path (code dummy G) (label p) a (t * (3*(Fintype.card R+1))) (label q) b := by
  induction h with
  | nil => rw [Nat.zero_mul]; exact Stack.Path.nil _ _
  | @step q a t last b rest ih =>
    let k := (G q (tops a)).1
    let e := (G q (tops a)).2
    let middle := fun r=>(e r).before (a r)
    have a1 := gather dummy G q a Finset.univ (fun _=>none)
    have a2 := clear dummy G k e a Finset.univ
    have a3 := fill dummy G k e middle Finset.univ
    simp only [full_pending,Finset.card_univ] at a1 a2 a3
    have result := ((a1.join a2).join a3).join ih
    convert result using 1
    ring

end Runs
end PhysicalPnp.OracleCertificateEnumeration.Parallel
