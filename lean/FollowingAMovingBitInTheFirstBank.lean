import MeasuringTheSignedHistory

/-! A fixed offset from the end can follow a moving coordinate
of the last word of the bare bank. -/
namespace SafeFind.Feedback
open Raw Strip Print

def behindBank (p : Source) (h : History) (g : Graph) :=
  let a := grid p.1
  let l := releases p.1
  (g,base a l p,
   (List.range l).map (fun i => location a l p (releaseKey i)),
   (List.range p.1).map (fun i => location a l p (targetKey a i 1)),
   signs a l p h, signs a l p (candidates p.1), index a l p h (report p.1 1 h))

variable {n i : ℕ} {u : Bool} {p : Source} {h : History} {w : Word}

theorem bareWord (legal : InRange p.1 h) (full : Full p.1 h (endPair p.1)) (g : Graph) :
    ∃ before w, transmit (liveQuery p h g) =
      (before ++ serialize w ++ [false]) ++ ([false,false] ++ serialize (behindBank p h g)) ∧
        w ∈ words p.1 1 h [(endPair p.1,on)] := by
  have eq : transmit (liveQuery p h g) = serialize p.1 ++
      (serialize h ++ (serialize (report p.1 1 h) ++ serialize (behindBank p h g))) := rfl
  obtain ⟨head,left,x,last,mem⟩ := lastBank legal full
  have bank : ∃ first, serialize (report p.1 1 h) =
      first ++ serialize x ++ [false,false,false] := by
    rw [last,listWire,splitWire]
    have endPart : payload [(endPair p.1,left++[(on,[x])])] =
        true :: (serialize (endPair p.1) ++ serialize (left++[(on,[x])])) := by
      simp only [payload,List.flatMap_singleton,put_pair]
    rw [endPart,listWire,splitWire]
    have sub : payload [(on,[x])]=
        true :: (serialize on ++ (true :: (serialize x ++ [false]))) := by
      simp only [payload,List.flatMap_singleton,put_pair,put_cons,put_nil]
    rw [sub]
    refine ⟨payload head ++ (true :: serialize (endPair p.1)) ++
      payload left ++ (true :: serialize on) ++ [true],?_⟩
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  obtain ⟨a,ok⟩ := bank
  rw [eq,ok]
  refine ⟨serialize p.1 ++ serialize h ++ a,x,?_,mem⟩
  simp only [List.append_assoc]
  rfl

theorem moveLeft (v rest : Word) (d : ℕ) :
    atRight (v ++ rest) (rest.length+d) = atRight v d := by
  simp only [atRight,List.reverse_append,bit,List.getD_eq_getElem?_getD,
    List.getElem?_append_right (show rest.reverse.length ≤ rest.length+d by simp),
    List.length_reverse,Nat.add_sub_cancel_left]

theorem movingRead (legal : InRange p.1 h)
    (full : Full p.1 h (endPair p.1)) (g : Graph) {y s j : ℕ}
    (slot : Stored p.1 h (s+3*j) u)
    (width : (serialize (behindBank p h g)).length=y+6*j) :
    atRight (transmit (liveQuery p h g)) (y+2+2*(p.1-(s+1)))=u := by
  obtain ⟨b,x,tail,mem⟩ := bareWord legal full g
  have len := ((trial_sample legal full.1 on 1).sound x mem).1.1
  have cost : y+2+2*(p.1-(s+1)) =
      ([false,false]++serialize (behindBank p h g)).length + 2*(x.length-(s+3*j+1)) := by
    have := slot.ok
    rw [List.length_append,width]
    simp only [List.length_cons,List.length_nil]
    omega
  rw [tail,cost,moveLeft,right_read]
  exact slot.copy legal full.1 mem

#print axioms movingRead
end SafeFind.Feedback
