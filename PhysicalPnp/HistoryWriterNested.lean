import PhysicalPnp.HistoryWriterStreamCompose

/-! Finite streaming programs can nest a loop under the *current* position
of an enclosing cursor. This implements relative unary fields inside a
variable-length record. Loop counters start at zero and are restored at the
return label; a distinct outer coordinate stays available to each child. -/
namespace PhysicalPnp.HistoryWriter.Nested

open Stream

inductive Script (R : Type) where
  | skip | bit (v : Bool)
  | seq (p q : Script R)
  | loop (index limit : R) (body : Script R)
  | on (r : R) (test : Mark→(R→Bool)→Bool) (yes no : Script R)

inductive LoopState (Q : Type) | test | body (q : Q) | bump deriving Fintype
inductive TestState (Q S : Type) | test | yes (q : Q) | no (s : S) deriving Fintype

def Script.PC : Script R→Type
  | .skip=>Empty | .bit _=>Unit | .seq p q=>p.PC⊕q.PC
  | .loop _ _ p=>LoopState p.PC | .on _ _ p q=>TestState p.PC q.PC

instance finPC : (p : Script R)→Fintype p.PC
  | .skip=>inferInstanceAs (Fintype Empty)
  | .bit _=>inferInstanceAs (Fintype Unit)
  | .seq p q=>letI:=finPC p; letI:=finPC q; inferInstanceAs (Fintype (p.PC⊕q.PC))
  | .loop _ _ p=>letI:=finPC p; inferInstanceAs (Fintype (LoopState p.PC))
  | .on _ _ p q=>letI:=finPC p; letI:=finPC q; inferInstanceAs (Fintype (TestState p.PC q.PC))

def Script.start : (p : Script R)→Option p.PC
  | .skip=>none | .bit _=>some ()
  | .seq p q=>Compose.toSecond q.start p.start
  | .loop ..=>some .test | .on ..=>some .test

def inLoop : Option Q→Option (LoopState Q)
  | none=>some .bump | some q=>some (.body q)

def loopCode (index limit : R) (G : Graph R Q) (start : Option Q) : Graph R (LoopState Q)
  | .test=>.point index (fun v=>if v.right (some limit) then .stay (inLoop start) else .reset none)
  | .body q=>(G q).map inLoop
  | .bump=>.point index (fun _=>.bump (some .test))

def chooseCode (r : R) (f : Mark→(R→Bool)→Bool) (G : Graph R Q) (p : Option Q)
    (H : Graph R S) (q : Option S) : Graph R (TestState Q S)
  | .test=>.point r (fun v=>.stay (if f v.raw (fun j=>v.right (some j)) then p.map .yes else q.map .no))
  | .yes i=>(G i).map (Option.map .yes)
  | .no j=>(H j).map (Option.map .no)

def Script.code : (p : Script R)→Graph R p.PC
  | .skip=>Empty.elim | .bit v=>fun _=>.emit v none
  | .seq p q=>Compose.seq p.code q.code q.start
  | .loop i l p=>loopCode i l p.code p.start
  | .on r f p q=>chooseCode r f p.code p.start q.code q.start

def Script.changes : Script R→R→Prop
  | .skip,_ | .bit _,_=>False
  | .seq p q,r | .on _ _ p q,r=>p.changes r ∨ q.changes r
  | .loop i _ p,r=>r=i ∨ p.changes r

def Script.Safe : Script R→Prop
  | .skip | .bit _=>True
  | .seq p q | .on _ _ p q=>p.Safe ∧ q.Safe
  | .loop i l p=>i≠l ∧ ¬p.changes i ∧ p.Safe

def fold (f : ℕ→Word) : ℕ→ℕ→Word
  | _,0=>[] | i,m+1=>f i++fold f (i+1) m

def testAt (x : Word) (a : R→ℕ) (r : R) (f : Mark→(R→Bool)→Bool) :=
  f (layout x [] (a r)) (fun j=>decide (a r<a j))

def Script.value [DecidableEq R] : Script R→Word→(R→ℕ)→Word
  | .skip,_,_=>[] | .bit v,_,_=>[v]
  | .seq p q,x,a=>p.value x a++q.value x a
  | .loop i l p,x,a=>fold (fun u=>p.value x (Function.update a i u)) 0 (a l)
  | .on r f p q,x,a=>if testAt x a r f then p.value x a else q.value x a

noncomputable def Script.cost : Script R→Polynomial ℕ
  | .skip=>0 | .bit _=>1
  | .seq p q=>p.cost+q.cost
  | .loop _ _ p=>Polynomial.X*(p.cost+2)+1
  | .on _ _ p q=>1+p.cost+q.cost

private theorem loop_path [DecidableEq R] (i l : R) (ne : i≠l) (G : Graph R Q)
    (start : Option Q) (x : Word) (a : R→ℕ) (zero_ : a i=0)
    (words : ℕ→Word) (cost : ℕ)
    (body : ∀j<a l,∀w,∃v≤cost,Path G x start ⟨Function.update a i j,w⟩ v none
      ⟨Function.update a i j,w++words j⟩)
    (j m : ℕ) (end_ : j+m=a l) (w : Word) :
    ∃v≤m*(cost+2)+1,Path (loopCode i l G start) x (some .test)
      ⟨Function.update a i j,w⟩ v none ⟨a,w++fold words j m⟩ := by
  induction m generalizing j w with
  | zero=>
    have he : j=a l := by omega
    refine ⟨1,by simp,.step ?_⟩
    have stop : next x ⟨Function.update a i j,w⟩ (loopCode i l G start .test)=(none,⟨a,w⟩) := by
      simp [loopCode,next,view,at_,Function.update_of_ne ne.symm,he,Stream.set,←zero_]
    rw [stop]
    simpa [fold] using (Path.nil (G:=loopCode i l G start) (x:=x) none (⟨a,w⟩ : Bank R))
  | succ m ih=>
    have lt : j<a l := by omega
    let b : Bank R:=⟨Function.update a i j,w⟩
    obtain ⟨u,hu,run⟩:=body j lt w
    have test : Path (loopCode i l G start) x (some .test) b 1 (inLoop start) b := by
      apply Path.step
      simpa [loopCode,next,view,at_,b,Function.update_of_ne ne.symm,lt] using
        (Path.nil (G:=loopCode i l G start) (x:=x) (inLoop start) b)
    have mid:=run.rename (F:=loopCode i l G start) LoopState.body inLoop (fun _=>rfl) (fun _=>rfl)
    have bump : Path (loopCode i l G start) x (some .bump) ⟨Function.update a i j,w++words j⟩ 1
        (some .test) ⟨Function.update a i (j+1),w++words j⟩ := by
      apply Path.step
      simpa [loopCode,next,Stream.set] using (Path.nil (G:=loopCode i l G start) (x:=x)
        (some .test) (⟨Function.update a i (j+1),w++words j⟩ : Bank R))
    obtain ⟨v,hv,tail⟩:=ih (j+1) (by omega) (w++words j)
    refine ⟨1+u+1+v,?_,?_⟩
    · rw [Nat.add_mul,one_mul]; omega
    · simpa only [fold,List.append_assoc] using ((test.append mid).append bump).append tail

/-- The source bound uses only an upper bound on the public integer cursors.
A child's target may be an outer loop index as it changes across records. -/
theorem executes [DecidableEq R] (p : Script R) (safe : p.Safe) (x : Word) (a : R→ℕ)
    (B : ℕ) (bounded : ∀r,a r≤B) (fresh : ∀r,p.changes r→a r=0) (w : Word) :
    ∃u≤p.cost.eval B,Path p.code x p.start ⟨a,w⟩ u none ⟨a,w++p.value x a⟩ := by
  induction p generalizing a w with
  | skip=>exact ⟨0,by simp [Script.cost],by simpa [Script.value] using
      (Path.nil (G:=(Script.skip (R:=R)).code) (x:=x) none (⟨a,w⟩ : Bank R))⟩
  | bit v=>exact ⟨1,by simp [Script.cost],.step (.nil _ _)⟩
  | seq p q hp hq=>
    obtain ⟨u,hu,one⟩:=hp safe.1 a bounded (fun r h=>fresh r (.inl h)) w
    obtain ⟨v,hv,two⟩:=hq safe.2 a bounded (fun r h=>fresh r (.inr h)) _
    exact ⟨u+v,by simpa [Script.cost] using Nat.add_le_add hu hv,by
      simpa only [Script.value,List.append_assoc] using Compose.seq_paths one two⟩
  | loop i l p ih=>
    have z:=fresh i (.inl rfl)
    obtain ⟨u,h,run⟩:=loop_path i l safe.1 p.code p.start x a z
      (fun j=>p.value x (Function.update a i j)) (p.cost.eval B) (by
        intro j hj w
        apply ih safe.2.2
        · intro r; by_cases e:r=i
          · subst r; simpa using (hj.le.trans (bounded l))
          · simpa [Function.update_of_ne e] using bounded r
        · intro r hr
          have ne : r≠i := by rintro rfl; exact safe.2.1 hr
          simpa [Function.update_of_ne ne] using fresh r (.inr hr)) 0 (a l) (by simp) w
    refine ⟨u,?_,?_⟩
    · apply h.trans; simp [Script.cost,bounded l]
    · have initial : Function.update a i 0=a := by rw [←z,Function.update_eq_self]
      simpa only [initial] using run
  | on r f p q hp hq=>
    by_cases t : testAt x a r f=true
    · obtain ⟨u,h,run⟩:=hp safe.1 a bounded (fun j h=>fresh j (.inl h)) w
      refine ⟨u+1,by simp [Script.cost]; omega,.step ?_⟩
      have eq : next x ⟨a,w⟩ ((Script.on r f p q).code .test)=(p.start.map TestState.yes,⟨a,w⟩) := by
        change ((if testAt x a r f then p.start.map TestState.yes else q.start.map TestState.no),_)=_
        rw [if_pos t]
      rw [eq]
      simpa [Script.value,t] using run.rename (F:=(Script.on r f p q).code) TestState.yes
        (Option.map TestState.yes) (fun _=>rfl) (fun _=>rfl)
    · obtain ⟨u,h,run⟩:=hq safe.2 a bounded (fun j h=>fresh j (.inr h)) w
      refine ⟨u+1,by simp [Script.cost]; omega,.step ?_⟩
      have eq : next x ⟨a,w⟩ ((Script.on r f p q).code .test)=(q.start.map TestState.no,⟨a,w⟩) := by
        change ((if testAt x a r f then p.start.map TestState.yes else q.start.map TestState.no),_)=_
        rw [if_neg t]
      rw [eq]
      simpa [Script.value,t] using run.rename (F:=(Script.on r f p q).code) TestState.no
        (Option.map TestState.no) (fun _=>rfl) (fun _=>rfl)

end PhysicalPnp.HistoryWriter.Nested
