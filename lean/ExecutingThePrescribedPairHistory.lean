import ActivatingOneRowOfTheHistory
import SafeFindExhaust

/-! An exact path interface. The hypotheses mention only the prescribed
answers at successive prefixes and fullness in the binary relaxation.
They impose no condition on existence of a target or preservation. -/
namespace SafeFind.Feedback
open Trials Trace

variable {p : Source} {h : History} {rule : Rule} {i : ℕ} {b : Ban}

def offered (n : ℕ) (h : History) := eligible n 0 (columns (report n 1 h))
def boardAt (p : Source) (h : History) := liveQuery p h (offered p.1 h)

structure Plan (p : Source) (rule : Rule) (h : History) : Prop where
  available : ∀ i (lt : i<h.length), Full p.1 (h.take i) h[i].1
  command : ∀ i (lt : i<h.length), rule (boardAt p (h.take i))=[h[i]]

theorem enabled (ok : Legal p.1 h) (full : Full p.1 h b.1) :
    issue S D p h=(true,boardAt p h,[],[]) := by
  have ne : (offered p.1 h).isEmpty=false :=
    List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem (member ok.1 full))
  change arrange 1 0 _ _ _ _ = _
  unfold arrange
  dsimp only [S]
  unfold offered at ne
  rw [ne,Longest.no_short ok]
  rfl

theorem Plan.prefixAt (o : Plan p rule h) (hi : i≤h.length) :
    run S D rule p i=(true,h.take i,[]) ∧ Legal p.1 (h.take i) := by
  induction i with
  | zero => exact ⟨rfl,by simp [Legal,InRange]⟩
  | succ k ih =>
    have lt : k<h.length := hi
    obtain ⟨prev,ok⟩ := ih lt.le
    have full := o.available k lt
    rw [run_succ,prev,step]
    have next : move S D rule p (h.take k)=([h[k]],[]) := by
      rw [move,act,enabled (b:=h[k]) ok full,if_pos rfl]
      change (validate (offered p.1 (h.take k)) (rule (boardAt p (h.take k))),[]) = _
      rw [o.command k lt,offered,valid_reply (b:=h[k]) (member ok.1 full)]
    rw [List.take_add_one,List.getElem?_eq_getElem lt,Option.toList_some]
    refine ⟨?_,ok.snoc full⟩
    change record (h.take k) (move S D rule p (h.take k))=_
    rw [next]
    rfl

theorem Plan.called (o : Plan p rule h) (lt : i<h.length) :
    Asked S D rule p i (h.take i) (report p.1 1 (h.take i)) (offered p.1 (h.take i)) := by
  obtain ⟨prev,ok⟩ := o.prefixAt lt.le
  have atNow := enabled (b:=h[i]) ok (o.available i lt)
  exact ⟨by rw [prev],by rw [prev],by rw [atNow],by rw [atNow];rfl⟩

theorem Plan.exposure (o : Plan p rule h) (lt : i<h.length) :
    Paid S D rule p i ↔
      (Live p (h.take i) → Live p (h.take (i+1))) := by
  have ask := o.called lt
  obtain ⟨_,ok⟩ := o.prefixAt lt.le
  rw [List.take_add_one,List.getElem?_eq_getElem lt,Option.toList_some]
  constructor
  · intro good yes
    obtain ⟨b,response,_,keep⟩ := good _ _ _ ask yes
    change rule (boardAt p (h.take i)) = [b] at response
    rw [o.command i lt] at response
    obtain rfl := List.cons.inj response |>.1
    exact keep
  · intro keep t r g other yes
    have eq := other.past.symm.trans ask.past
    subst t
    have canonical := other.data.symm.trans ask.data
    obtain ⟨rfl,rfl⟩ : r=report p.1 1 (h.take i) ∧ g=offered p.1 (h.take i) := by
      simpa using canonical
    exact ⟨h[i],o.command i lt,member ok.1 (o.available i lt),keep yes⟩

theorem Plan.settles (o : Plan p rule h) (done : ∀ e, ¬ Full p.1 h e) :
    solve S D rule p≠[] ↔ Live p h := by
  obtain ⟨prev,ok⟩ := o.prefixAt (Nat.le_refl h.length)
  rw [List.take_length] at prev ok
  have nil : offered p.1 h=[] := by
    by_contra ne
    obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ ne
    exact done e ((column_iff (by decide) ok.1 e).mp ((eligible_iff ..).mp he).1)
  let z := issue S D p h
  have endOrder : z=(false,boardAt p h,[],
      verify p (words p.1 (limit p.1 0+1) h [])) := by
    change arrange 1 0 _ _ _ _ = _
    unfold arrange
    dsimp only [S]
    change (if (offered p.1 h).isEmpty then _ else _) = _
    rw [nil]
    simp [boardAt,liveQuery,D,nil]
    exact nil
  let endState := record h z.2.2
  have final : endState.1=false := by unfold endState;rw [endOrder];rfl
  have stop (j : ℕ) : run S D rule p (h.length+1+j)=endState := by
    induction j with
    | zero =>
      rw [Nat.add_zero,run_succ,prev,step]
      change record h (move S D rule p h)=_
      rw [move,act,if_neg (show z.1≠true by rw [endOrder];simp)]
    | succ k ih =>
      rw [←Nat.add_assoc,run_succ,ih]
      simp [step,final]
  have smaller : h.length+1≤fuel p := by
    rw [fuel,number_edges]
    exact Nat.succ_le_succ (Legal.length (p:=p) ok)
  have go := stop (fuel p-(h.length+1))
  rw [Nat.add_sub_of_le smaller] at go
  have iff : Current p endState ↔ Live p h :=
    local_only (S:=S) (D:=D) (show 0<1 by decide) ok (show z.1=false by rw [endOrder])
  rw [Current,if_neg (by rw [final];decide)] at iff
  rw [solve,go]
  exact iff

#print axioms Plan.settles

/-- Consume the schedule at the actual operation in Raw.binary.
All off-path histories and all impossible inputs are unrestricted. -/
theorem Plan.signed {c : Machine.Table} {clock : Bound}
    (o : Plan p (reader Raw.transmit c clock) h) (shape : Padding.Shape p)
    (initial : Live p []) (done : ∀ e, ¬ Full p.1 h e) :
    Raw.Calls S D c clock p ↔ Live p h := by
  have pos : 0<S p.1 := show 0<1 by decide
  rw [Raw.calls_iff shape,required_iff shape pos,←o.settles done,
    exact_path pos,and_iff_right initial]

#print axioms Plan.signed

#print axioms Plan.called
#print axioms Plan.exposure
end SafeFind.Feedback
