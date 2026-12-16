import MeasuringTheSignedHistory

/-! Shift a fixed absolute address by changing two gaps.
The two compared earlier bits move in opposite directions. -/

namespace SafeFind.Feedback
open Raw Strip Print

def scaleGap (p : Source) (a l : ℕ) :=
   pitch (period a l p) - 1944

def chargePair (p : Source) (a l i j small big : ℕ) (x : Bool) :=
    place a l p ((i,i+small),(x,false)) + place a l p ((j,j+big),(!x,false))

theorem readRoom (p : Source) (a l : ℕ) :
    pitch (period a l p)=1944+scaleGap p a l := by
  have hi : 1944 ≤ pitch (period a l p) := by
    have := room a l p
    unfold pitch
    omega
  unfold scaleGap
  omega

theorem shiftPair (p : Source) (a l i j small big d : ℕ) (gap : big=small+4*d)
    (x : Bool) :
    chargePair p a l i j small big x + 8*scaleGap p a l*(d*x.toNat) =
    chargePair p a l i j small big false := by
  cases x
  · simp
  subst big
  simp [chargePair,place,location,banKey,address,Print.mark,startT,readRoom p a l,
    Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm]
  omega

def center (p : Source) (a l i j : ℕ) := location a l p (comparePair a i j)

theorem balanced (p : Source) (a l i j d : ℕ) (bound : 2*d≤j) :
    2*center p a l (i+2*d) (j-2*d) = 2*center p a l i j + 8*scaleGap p a l*d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le bound
  simp [center,location,comparePair,address,Print.mark,startT,readRoom p a l,
    Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm]
  omega

theorem readLeft {s : Word} {f b : ℕ} (pos : s.length=f+1+b) :
    bit s f = atRight s b := by
  simp only [atRight,bit,List.getD_eq_getElem?_getD,List.getElem?_reverse (show b<s.length by omega)]
  rw [show s.length-1-b=f by omega]

theorem steer {p : Source} {h : History} {g : Graph} {i j d pos : ℕ} {u : Bool}
    (shape : Padding.Shape p) (valid : InRange p.1 h)
    (full : Full p.1 h (endPair p.1)) (lo : Stored p.1 h (i+2*d) u)
    (hi : Stored p.1 h (j-2*d) false) (ordered : i+2*d<j-2*d)
    (pay :
      let a := grid p.1
      let l := releases p.1
      fixedCost p h g + (h.map (place a l p)).sum + 8*scaleGap p a l*d =
        pos+1+2*((file a l p h (l-1)).1-center p a l i j)) :
    bit (transmit (liveQuery p h g)) pos = u := by
  let a := grid p.1
  let l := releases p.1
  have d₀ : Layout p.1 a l := square_layout shape
  have ready := bankParity shape valid full g lo hi ordered
  change atRight (transmit (liveQuery p h g)) (2*((file a l p h (l-1)).1-
    center p a l (i+2*d) (j-2*d))) = (u ^^ false) at ready
  have cheap : center p a l (i+2*d) (j-2*d) < (file a l p h (l-1)).1 := by
    have li := lo.ok
    have ri := hi.ok
    rw [d₀.square] at li ri
    have ai := target_bound li
    have aj := target_bound ri
    have ok : Interior (names a) (comparePair a (i+2*d) (j-2*d)) := by
      simp only [Interior,comparePair]
      unfold startT at *
      omega
    exact (Raw.inside (l:=l) (p:=p) ok).trans_le (Nat.le_add_right ..)
  refine Eq.trans (readLeft ?_) (ready.trans (show (u ^^ false) = u by cases u <;> rfl))
  rw [transmitSize shape valid]
  have eq := balanced p a l i j d (by omega)
  change fixedCost p h g + (h.map (place a l p)).sum + 8*scaleGap p a l*d =
        pos+1+2*((file a l p h (l-1)).1-center p a l i j) at pay
  unfold a l at *
  omega

#print axioms shiftPair
#print axioms balanced
#print axioms steer

end SafeFind.Feedback
