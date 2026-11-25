import PhysicalPnp.WiringCurveNativeLexer

/-! Semantics of the finite raw token controller. A saved address is a cursor
on the original tape. The executable specification can use its natural value
at each occurrence; the compiled machine checks the same tests by finite
carries on two windows. -/
namespace PhysicalPnp.WiringCurve.Native.Lexer

open BinarySATRaw (digitsCode)
open private frame from PhysicalPnp.HistoryCNF
open BinarySATWindows (window)

def takeName : Word→Option (Word×Word)
  | false::xs=>some ([],xs)
  | true::b::xs=>(takeName xs).map (fun z=>(b::z.1,z.2))
  | _=>none

@[simp] theorem take_bytes (ds tail : Word) : takeName (digitsCode ds++tail)=some (ds,tail) := by
  induction ds with
  | nil=>rfl
  | cons b ds ih=>change (takeName (digitsCode ds++tail)).map _=_;rw [ih];rfl

theorem name_split {xs ds tail : Word} (h : takeName xs=some (ds,tail)) : xs=digitsCode ds++tail := by
  match xs with
  | false::xs=>simp only [takeName,Option.some.injEq,Prod.mk.injEq] at h;obtain ⟨rfl,rfl⟩:=h;rfl
  | true::b::xs=>
    cases rec:takeName xs with
    | none=>simp [takeName,rec] at h
    | some z=>rcases z with ⟨d,t⟩
              simp only [takeName,rec,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
              obtain ⟨rfl,rfl⟩:=h
              rw [name_split rec];rfl
  | []|[true]=>simp [takeName] at h
termination_by xs.length

def tests (base ds : Word) : Matches := fun k=>decide (num ds=(if k.1 then num base else 0)+k.2.val)

def eval (P : Parser Q) : ℕ→Q→Word→Word→Bool
  | 0,_,_,_=>false
  | t+1,q,base,x=>match P.command q with
    | .finish b=>b && x.isEmpty
    | .bit f=>match x with | []=>false | d::ds=>eval P t (f d) base ds
    | .name save f=>match takeName x with
      | none=>false
      | some (ds,tail)=>lastDigit true ds && eval P t (f (tests base ds)) (if save then ds else base) tail

def scan (P : Parser Q) (x : Word) : Bool := eval P (x.length+1) P.start [] x

private theorem emptyCan : Canonical [] := by simpa using canonical_bits 0

private def score (s : Bank) (ds ref : Word) : Matches := fun k=>
  (get s k).2 && compare (get s k).1 ds (if k.1 then ref else [])

private theorem score_seed (ds ref : Word) (good : Canonical ref) : score seed ds ref=tests ref ds := by
  funext k;apply Bool.eq_iff_iff.mpr
  rcases k with ⟨rel,c⟩;cases rel
  · simpa [score,tests,show num []=0 by rfl] using compare_iff c ds [] emptyCan
  · simpa [score,tests] using compare_iff c ds ref good

private theorem score_nil (s : Bank) (ref : Word) : score s [] ref=result s ref.head?.isSome := by
  funext k;rcases k with ⟨b,c⟩
  cases b <;> cases ref <;> simp [score,result,compare]

private theorem score_cons (s : Bank) (d : Bool) (ds ref : Word) :
    score (tick s (ref.headD false) d) ds ref.tail=score s (d::ds) ref := by
  funext k;rcases k with ⟨b,c⟩;cases b <;> cases ref <;> simp [score,compare,Bool.and_assoc]

private def bytes (xs : Word) : List Mark := xs.map Mark.bit++[.delimiter]
private def nameBytes (ds : Word) (tail : List Mark) := (digitsCode ds).map Mark.bit++tail

private theorem bytes_split (ds tail : Word) : bytes (digitsCode ds++tail)=nameBytes ds (bytes tail) := by
  simp [bytes,nameBytes,List.append_assoc]

private inductive Ref | empty (ptr : List Mark) | saved (ds : Word) (rest : List Mark)
private def Ref.stored : Ref→Bool | .empty _=>false | .saved ..=>true
private def Ref.ds : Ref→Word | .empty _=>[] | .saved ds _=>ds
private def Ref.ptr : Ref→List Mark | .empty s=>s | .saved ds rest=>nameBytes ds rest
private def Ref.next : Ref→Ref | .saved (_::ds) rest=>.saved ds rest | other=>other
private def Ref.save (r : Ref) (b : Bool) (ds : Word) (tail : List Mark) := if b then Ref.saved ds tail else r

private theorem Ref.peek (r : Ref) : (if r.stored then part (window r.ptr) else none)=r.ds.head? := by
  cases r with
  | empty=>rfl
  | saved ds rest=>cases ds <;> rfl
@[simp] private theorem Ref.next_stored (r : Ref) : r.next.stored=r.stored := by
  cases r with | empty=>rfl | saved ds rest=>cases ds <;> rfl
@[simp] private theorem Ref.next_ds (r : Ref) : r.next.ds=r.ds.tail := by
  cases r with | empty=>rfl | saved ds rest=>cases ds <;> rfl
private theorem Ref.next_ptr (r : Ref) : r.next.ptr=(if r.ds.head?.isSome then r.ptr.tail.tail else r.ptr) := by
  cases r with | empty=>rfl | saved ds rest=>cases ds <;> rfl
private theorem Ref.save_stored (r : Ref) (b) (ds tail) : (r.save b ds tail).stored=(b || r.stored) := by cases b <;> rfl
private theorem Ref.save_ds (r : Ref) (b) (ds tail) : (r.save b ds tail).ds=(if b then ds else r.ds) := by cases b <;> rfl
private theorem Ref.save_ptr (r : Ref) (b) (ds tail) : (r.save b ds tail).ptr=(if b then nameBytes ds tail else r.ptr) := by cases b <;> rfl

private theorem digit_path (P : Parser Q) {q save f} (cmd : P.command q=.name save f)
    (ds : Word) (r : Ref) (store tail : List Mark) (last : Bool) (s : Bank) (ans : Bool)
    (done_ : if lastDigit last ds then ∀ cmp,Halts P (.main (f (score s ds r.ds)) (save || r.stored)) ⟨tail,store,cmp⟩ ans
             else ans=false) :
    Halts P (.digits q r.stored last s) ⟨nameBytes ds tail,store,r.ptr⟩ ans := by
  induction ds generalizing r last s with
  | nil=>
    cases last
    · change ans=false at done_;subst ans;apply stop
      simp [action,cmd,Function.comp_apply,view,window,nameBytes,digitsCode,frame]
    · change ∀ cmp,Halts P _ _ _ at done_
      apply takeStep (q':=.main (f (result s r.ds.head?.isSome)) (save || r.stored)) (e:=.one)
      · simp only [action,cmd,Function.comp_apply,view]
        change Sum.inr (State.main (f (result s _)) _,Edit.one)=_
        rw [Ref.peek]
      · simpa only [edit,score_nil] using done_ r.ptr
  | cons d ds ih=>
    apply takeStep (q':=.digits q r.stored d (tick s (r.ds.headD false) d)) (e:=.digits r.ds.head?.isSome)
    · simp only [action,cmd,Function.comp_apply,view]
      change Sum.inr (State.digits q r.stored d (tick s _ d),Edit.digits _)=_
      rw [Ref.peek,show r.ds.head?.getD false=r.ds.headD false by cases r.ds <;> rfl]
    · have tailrun:=ih r.next d (tick s (r.ds.headD false) d) (by simpa only [Ref.next_stored,Ref.next_ds,score_cons,lastDigit] using done_)
      simpa only [edit,Ref.next_stored,Ref.next_ptr] using tailrun

private theorem bad_path (P : Parser Q) {q save f} (cmd : P.command q=.name save f)
    (xs : Word) (r : Ref) (store : List Mark) (last : Bool) (s : Bank) (bad : takeName xs=none) :
    Halts P (.digits q r.stored last s) ⟨bytes xs,store,r.ptr⟩ false := by
  match xs with
  | []=>apply stop;simp [action,cmd,Function.comp_apply,view,window,bytes]
  | [true]=>apply stop;simp [action,cmd,Function.comp_apply,view,window,bytes]
  | false::_=>simp [takeName] at bad
  | true::d::xs=>
    apply takeStep (q':=.digits q r.stored d (tick s (r.ds.headD false) d)) (e:=.digits r.ds.head?.isSome)
    · simp only [action,cmd,Function.comp_apply,view]
      change Sum.inr (State.digits q r.stored d (tick s _ d),Edit.digits _)=_
      rw [Ref.peek,show r.ds.head?.getD false=r.ds.headD false by cases r.ds <;> rfl]
    · have tail:=bad_path P cmd xs r.next store d (tick s (r.ds.headD false) d) (by simpa [takeName] using bad)
      simpa only [edit,Ref.next_stored,Ref.next_ptr] using tail
termination_by xs.length

private theorem eval_run (P : Parser Q) (n : ℕ) (q : Q) (r : Ref) (xs : Word) (cmp : List Mark)
    (can : Canonical r.ds) (room : xs.length<n) :
    Halts P (.main q r.stored) ⟨bytes xs,r.ptr,cmp⟩ (eval P n q r.ds xs) := by
  induction n generalizing q r xs cmp with
  | zero=>omega
  | succ n ih=>
    cases cmd:P.command q with
    | finish b=>apply stop;cases xs <;> simp [eval,cmd,action,view,bytes,window]
    | bit f=>
      cases xs with
      | nil=>apply stop;simp [eval,cmd,action,view,bytes,window]
      | cons d ds=>
        apply takeStep (q':=.main (f d) r.stored) (e:=.one)
        · simp [action,cmd,view,bytes,window]
        · simpa only [eval,cmd,edit] using ih (f d) r ds cmp can (by simp at room;omega)
    | name save f=>
      apply takeStep (q':=.digits q r.stored true seed) (e:=.begin save)
      · simp [action,cmd]
      · cases parse:takeName xs with
        | none=>simpa only [eval,cmd,parse,edit] using bad_path P cmd xs r (if save then bytes xs else r.ptr) true seed parse
        | some pair=>
          rcases pair with ⟨ds,t⟩
          have split:=name_split parse;subst xs
          simp only [edit,eval,cmd,take_bytes,bytes_split]
          apply digit_path P cmd
          cases ok:lastDigit true ds
          · rfl
          · simp only [↓reduceIte,Bool.true_and]
            intro finalCmp
            let r':=r.save save ds (bytes t)
            have good : Canonical r'.ds:=by
              rw [show r'.ds=(if save then ds else r.ds) from Ref.save_ds ..]
              split
              · exact (last_canonical ds).mp ok
              · exact can
            have narrow : t.length<n:=by
              have pos:0<(digitsCode ds).length:=by cases ds <;> simp [digitsCode,frame]
              simp only [List.length_append] at room;omega
            have more:=ih (f (tests r.ds ds)) r' t finalCmp good narrow
            simpa only [r',Ref.save_stored,Ref.save_ds,Ref.save_ptr,score_seed ds r.ds can] using more

/-- One fixed ordinary one-head machine on arbitrary raw input. -/
theorem native_scan [Fintype Q] (P : Parser Q) (x : Word) :
    ((machine P).run ((machine P).initial x []) (clock.eval x.length)).control=.halt (scan P x) := by
  let ptr:=bytes x
  exact native P x (scan P x) (eval_run P (x.length+1) P.start (.empty ptr) x ptr emptyCan (by omega))

theorem inP [Fintype Q] (P : Parser Q) : InP (scan P) :=
  ⟨machine P,clock,native_scan P⟩

end PhysicalPnp.WiringCurve.Native.Lexer
