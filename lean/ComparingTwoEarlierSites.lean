import SuffixOfTheSignedBank

/-! The last trial can answer a two-input question in one ordinary
serialized bit. The example is chosen by the caller, not the reader. -/

namespace SafeFind.Feedback
open Strip Print Raw

def apart (i : ℕ) (e : Edge) :=
  (e.1<i ∨ i+1<e.1) ∧ (e.2<i ∨ i+1<e.2)

structure Stored (n : ℕ) (h : History) (i : ℕ) (u : Bool) : Prop where
  ok : i+1<n
  last : apart i (endPair n)
  written : ab i u ∈ h
  privatePair : ∀ r∈h, r=ab i u ∨ apart i r.1

variable {p : Source} {g : Graph} {n i j : ℕ} {u v : Bool} {h : History} {w : Word}

theorem Stored.copy (atSite : Stored n h i u) (legal : InRange n h)
    (valid : Valid n (endPair n)) (hw : w∈words n 1 h [(endPair n,on)]) :
    bit w (i+1)=u := by
  have sat := (trial_sample legal valid on 1).sound w hw
  have size := sat.1.1
  have bound := atSite.ok
  let z := (List.range n).map (fun k =>
    if k=i then false else if k=i+1 then u else bit w k)
  have hi : bit z i=false := by simp [z,peek (show i<n by omega)]
  have hj : bit z (i+1)=u := by simp [z,peek bound]
  have other (k) (lt : k<n) (off : k<i ∨ i+1<k) :
      bit z k=bit w k := by
    simp [z,peek lt,show k≠i by omega, show k≠i+1 by omega]
  have skip (e : Edge) (he : Valid n e) (off : apart i e) :
      observe z e=observe w e :=
    Prod.ext (other _ (he.1.trans he.2) off.1) (other _ he.2 off.2)
  have alt : Trial n h (endPair n) on z := by
    refine ⟨⟨by simp [z],?_⟩,(skip _ valid atSite.last).trans sat.2⟩
    intro r hr
    rcases atSite.privatePair r hr with rfl | sp
    · simp [ab,observe,hi,hj]
    · rw [skip _ (legal _ hr) sp]
      exact sat.1.2 r hr
  have first := firstTrial legal valid hw alt
  have earlier (k) (lt : k<i) := other k (by omega) (Or.inl lt)
  have zero : bit w i=false := by
    cases e : bit w i
    · rfl
    · exact False.elim (first ⟨i,by omega,earlier,hi,e⟩)
  have more (k) (lt : k<i+1) : bit z k=bit w k := by
    by_cases e : k=i
    · subst k; exact hi.trans zero.symm
    exact earlier _ (by omega)
  have ban := sat.1.2 _ atSite.written
  simp only [ab,observe,zero] at ban
  cases u with
  | false =>
    cases e : bit w (i+1)
    · rfl
    · exact False.elim (first ⟨i+1,bound,more,hj,e⟩)
  | true =>
    cases e : bit w (i+1)
    · rw [e] at ban; exact False.elim (ban rfl)
    · rfl

def comparePair (a i j : ℕ) : Tap := (startT a (i+1),startT a (j+1),1)

theorem bankParity (shape : Padding.Shape p) (legal : InRange p.1 h)
    (full : Full p.1 h (endPair p.1)) (g : Graph)
    (left : Stored p.1 h i u) (right : Stored p.1 h j v) (lt : i<j) :
    pickup (liveQuery p h g) (location (grid p.1) (releases p.1) p
      (comparePair (grid p.1) i j)) = (u ^^ v) := by
  let a := grid p.1
  let l := releases p.1
  have d : Layout p.1 a l := square_layout shape
  have last : l-1<l := Nat.sub_lt d.positive (by decide)
  obtain ⟨pre,x,eq,mem⟩ := lastIndex legal full d.positive p a
  have ok := ((trial_sample legal full.1 on 1).sound x mem).1
  have go := emitted (j:=l-1) shape d legal ok (.inl last)
  have see := fills shape d go.rows
  have hi : i+1<sites a := d.square ▸ left.ok
  have hj : j+1<sites a := d.square ▸ right.ok
  have ai := target_bound hi
  have aj := target_bound hj
  have inside : Interior (names a) (comparePair a i j) := by
    simp only [Interior,comparePair]
    unfold startT at *
    omega
  obtain ⟨head,hence⟩ := tailData (liveQuery p h g) pre
    ((endPair p.1,on),x,l-1,presented a l p h (l-1) x) eq
  change atRight (transmit _) (2*((file a l p h (l-1)).1 -
    location a l p (comparePair a i j))) = _
  rw [hence,←completeLength see.printed h]
  refine right_read.trans ?_
  change bit (complete a l p h (l-1) (expand a l p (Strip.emit a l (l-1) x)))
    (location a l p (comparePair a i j)) = _
  rw [prev_bit see.printed inside,Bool.eq_iff_iff,see.literal _ inside]
  have len := lift_size (l:=l) (j:=l-1) (v:=x) d.pos
  simp only [fires,comparePair,Strip.emit]
  rw [first_pos (by rw [len]; omega),first_pos (by rw [len]; omega),
    lift_first hi,lift_first hj,left.copy legal full.1 mem,right.copy legal full.1 mem]
  cases u <;> cases v <;> decide

/-- One common control enforces XOR by two paths. Each edge sign reads
just one of the inputs. No changing canonical word is used here. -/
def enforce (a b z w₀ w₁ q : Bool) : Prop :=
  (z=false → w₀=a) ∧ (z=true → w₁=a) ∧
  (q=false → w₀=b) ∧ (q=false → w₁=(!b))

theorem commonControl : ∀ a b z w₀ w₁ : Bool,
    enforce a b z w₀ w₁ false ↔
      z=(a ^^ b) ∧ w₀=b ∧ w₁=(!b) := by
  unfold enforce
  decide

theorem closing : ∀ q s t : Bool,
    ((q=true → s=true) ∧ (q=true → t=false) ∧ (s=true → t=true)) ↔
    (q=false ∧ (s=true → t=true)) := by decide

#print axioms bankParity
#print axioms commonControl
#print axioms closing
end SafeFind.Feedback
