import SteeringAReadBetweenSignedInputs

/-! The last charged bit can be either predecessor or a conjunction on
them, with a selectable constant on the opposite rail. The caller then
has the two corrections available from a terminal chain. -/

namespace SafeFind.Feedback
open Raw Strip Print

def offThree (i : ℕ) (e : Edge) :=
  (e.1<i ∨ i+2<e.1) ∧ (e.2<i ∨ i+2<e.2)

def beforeAnd (i : ℕ) (y : Bool) : Ban := ((i+1,i+2),(!y,false))
def afterAnd (i : ℕ) (x : Bool) : Ban := ((i,i+2),(x,true))

structure Three (n : ℕ) (h : History) (i : ℕ) (x y : Bool) : Prop where
  ok : i+2<n
  last : offThree i (endPair n)
  a : beforeAnd i y ∈ h
  b : afterAnd i x ∈ h
  clear : ∀ r∈h, r=beforeAnd i y ∨ r=afterAnd i x ∨ offThree i r.1

variable {p : Source} {g : Graph} {n i j : ℕ} {x y v : Bool} {h : History} {w : Word}

private theorem firstAnd : ∀ x y a b : Bool,
    (a,b) ≠ (!y,false) → (false,b) ≠ (x,true) →
    (a=true → ((!x) && y)=true) →
    (a=((!x) && y) → b=true → (x && y)=true) → b=(x && y) := by decide

theorem Three.copy (row : Three n h i x y) (legal : InRange n h)
    (valid : Valid n (endPair n)) (hw : w∈words n 1 h [(endPair n,on)]) :
    bit w (i+2)=(x && y) := by
  have sat := (trial_sample legal valid on 1).sound w hw
  have bound := row.ok
  let z := (List.range n).map (fun k =>
    if k=i then false else if k=i+1 then (!x) && y else
      if k=i+2 then x && y else bit w k)
  have ha : bit z i=false := by simp [z,peek (show i<n by omega)]
  have hb : bit z (i+1)=((!x) && y) := by simp [z,peek (show i+1<n by omega)]
  have hc : bit z (i+2)=(x && y) := by simp [z,peek bound]
  have other (k) (lt : k<n) (off : k<i ∨ i+2<k) :
      bit z k=bit w k := by
    simp [z,peek lt,show k≠i by omega, show k≠i+1 by omega, show k≠i+2 by omega]
  have skip (e : Edge) (he : Valid n e) (off : offThree i e) :
      observe z e=observe w e :=
    Prod.ext (other _ (he.1.trans he.2) off.1) (other _ he.2 off.2)
  have alt : Trial n h (endPair n) on z := by
    refine ⟨⟨by simp [z],?_⟩,(skip _ valid row.last).trans sat.2⟩
    intro r hr
    rcases row.clear r hr with rfl | rfl | sp
    · simp only [beforeAnd,observe,hb,hc]
      cases x <;> cases y <;> decide
    · simp only [afterAnd,observe,ha,hc]
      cases x <;> cases y <;> decide
    · rw [skip _ (legal _ hr) sp]
      exact sat.1.2 r hr
  have first := firstTrial legal valid hw alt
  have earlier (k) (lt : k<i) := other k (by omega) (Or.inl lt)
  have zero : bit w i=false := by
    cases e : bit w i
    · rfl
    · exact False.elim (first ⟨i,by omega,earlier,ha,e⟩)
  have more (k) (lt : k<i+1) : bit z k=bit w k := by
    by_cases e : k=i
    · subst k; exact ha.trans zero.symm
    exact earlier _ (by omega)
  have a := sat.1.2 _ row.a
  have b := sat.1.2 _ row.b
  simp only [beforeAnd,afterAnd,observe,zero] at a b
  apply firstAnd x y _ _ a b
  · intro e
    cases e' : (!x) && y
    · exact False.elim (first ⟨i+1,by omega,more,hb.trans e',e⟩)
    · rfl
  · intro mid e
    have next (k) (lt : k<i+2) : bit z k=bit w k := by
      by_cases g : k=i+1
      · subst k; exact hb.trans mid.symm
      exact more _ (by omega)
    cases e' : x && y
    · exact False.elim (first ⟨i+2,bound,next,hc.trans e',e⟩)
    · rfl

def finalBit (a b z : Bool) := if z then !b else a

theorem terminalCorrections : ∀ a b z : Bool,
    let f := finalBit a b z
    ((a ^^ f)=true → z=true) ∧ (z=true → (b ^^ f)=true) := by decide

def putLast (a b lo hi : Bool) :=
  if lo then
    if hi then (!b,true,false) else (!a,b,true)
  else if hi then (a,!b,false) else (a,true,false)

theorem selectLast : ∀ a b lo s t hi : Bool,
    let z := if a then (if b then hi else t) else (if b then s else lo)
    let q := putLast a b lo hi
    ((q.1 && q.2.1) ^^ q.2.2) = finalBit a b z := by decide

theorem exchangeName (p : Source) (a l i j d : ℕ) (x : Bool) :
    place a l p ((i,i+d),(x,true)) + place a l p ((j,j+d),(!x,true)) =
    place a l p ((i,i+d),(false,true)) + place a l p ((j,j+d),(true,true)) := by
  cases x
  · rfl
  · simp [place,location,banKey,address,Print.mark,startT,Nat.mul_add,Nat.add_mul]
    omega

/-- The comparison leaves its first two names in physical order with
the computed trial value third. All other components remain on the tape. -/
theorem threeParity (shape : Padding.Shape p) (legal : InRange p.1 h)
    (full : Full p.1 h (endPair p.1)) (g : Graph)
    (left : Three p.1 h i x y) (right : Stored p.1 h j v) (lt : i+1<j) :
    pickup (liveQuery p h g) (location (grid p.1) (releases p.1) p
      (comparePair (grid p.1) (i+1) j)) = ((x && y) ^^ v) := by
  let a := grid p.1
  let l := releases p.1
  have d : Layout p.1 a l := square_layout shape
  have last : l-1<l := Nat.sub_lt d.positive (by decide)
  obtain ⟨pre,w,eq,mem⟩ := lastIndex legal full d.positive p a
  have ok := ((trial_sample legal full.1 on 1).sound w mem).1
  have go := emitted (j:=l-1) shape d legal ok (.inl last)
  have see := fills shape d go.rows
  have hi : i+1+1<sites a := d.square ▸ left.ok
  have hj : j+1<sites a := d.square ▸ right.ok
  have ai := target_bound hi
  have aj := target_bound hj
  have inside : Interior (names a) (comparePair a (i+1) j) := by
    simp only [Interior,comparePair]
    unfold startT at *
    omega
  obtain ⟨head,hence⟩ := tailData (liveQuery p h g) pre
    ((endPair p.1,on),w,l-1,presented a l p h (l-1) w) eq
  change atRight (transmit _) (2*((file a l p h (l-1)).1 -
    location a l p (comparePair a (i+1) j))) = _
  rw [hence,←completeLength see.printed h]
  refine right_read.trans ?_
  change bit (complete a l p h (l-1) (expand a l p (Strip.emit a l (l-1) w)))
    (location a l p (comparePair a (i+1) j)) = _
  rw [prev_bit see.printed inside,Bool.eq_iff_iff,see.literal _ inside]
  have len := lift_size (l:=l) (j:=l-1) (v:=w) d.pos
  simp only [fires,comparePair,Strip.emit]
  rw [first_pos (by rw [len]; omega),first_pos (by rw [len]; omega),
    lift_first hi,lift_first hj,left.copy legal full.1 mem,right.copy legal full.1 mem]
  cases x <;> cases y <;> cases v <;> decide

theorem steerLast {d pos : ℕ} (shape : Padding.Shape p) (legal : InRange p.1 h)
    (full : Full p.1 h (endPair p.1))
    (lo : Three p.1 h (i+4*d) x y)
    (hi : Stored p.1 h (j-4*d) v) (ordered : i+4*d+1<j-4*d)
    (pay :
      let a := grid p.1
      let l := releases p.1
      fixedCost p h g + (h.map (place a l p)).sum + 16*scaleGap p a l*d =
        pos+1+2*((file a l p h (l-1)).1-center p a l (i+1) j)) :
    bit (transmit (liveQuery p h g)) pos = ((x && y) ^^ v) := by
  let a := grid p.1
  let l := releases p.1
  have d₀ : Layout p.1 a l := square_layout shape
  have ready := threeParity shape legal full g lo hi ordered
  change atRight (transmit _) (2*((file a l p h (l-1)).1-
    center p a l (i+4*d+1) (j-4*d))) = _ at ready
  have cheap : center p a l (i+4*d+1) (j-4*d) < (file a l p h (l-1)).1 := by
    have li := lo.ok
    have ri := hi.ok
    rw [d₀.square] at li ri
    have ai := target_bound li
    have aj := target_bound ri
    have ok : Interior (names a) (comparePair a (i+4*d+1) (j-4*d)) := by
      simp only [Interior,comparePair]
      unfold startT at *
      omega
    exact (Raw.inside (l:=l) (p:=p) ok).trans_le (Nat.le_add_right ..)
  refine Eq.trans (readLeft ?_) ready
  rw [transmitSize shape legal]
  have eq := balanced p a l (i+1) j (2*d) (by omega)
  rw [show i+1+2*(2*d)=i+4*d+1 by omega,show 2*(2*d)=4*d by omega] at eq
  change fixedCost p h g + (h.map (place a l p)).sum + 16*scaleGap p a l*d =
        pos+1+2*((file a l p h (l-1)).1-center p a l (i+1) j) at pay
  rw [show 8*scaleGap p a l*(2*d) = 16*scaleGap p a l*d by
    rw [← Nat.mul_assoc, Nat.mul_comm _ 2, ← Nat.mul_assoc]] at eq
  change fixedCost p h g + (h.map (place a l p)).sum =
    pos+1+2*((file a l p h (l-1)).1-center p a l (i+4*d+1) (j-4*d))
  omega

#print axioms exchangeName
#print axioms threeParity
#print axioms steerLast

#print axioms Three.copy
#print axioms terminalCorrections
#print axioms selectLast

end SafeFind.Feedback
