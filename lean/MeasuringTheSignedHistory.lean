import MeasuringTheLastRows

/-! The displacement of a fixed read across the printed list of previous bans.
All list elements, candidate signs, and earlier words remain on the tape. -/

namespace SafeFind.Feedback
open Strip Print Raw

variable {n i j a l : ℕ} {p : Source} {h : History} {e : Edge}

theorem payloadCost {A : Type} [Wire A] (xs : List A) :
    (serialize xs).length=(payload xs).length+1 := by
  simp only [listWire xs,List.length_append,List.length_singleton]

def entryCost (n : ℕ) (e : Edge) := e.1+e.2+8*n+28

theorem shelfOne (legal : InRange n h) (full : Full n h e) (u : Pattern) :
    (serialize (u,words n 1 h [(e,u)])).length=2*n+5 := by
  obtain ⟨x,hx,sat⟩ := only legal full u
  rcases u with ⟨b,c⟩
  simp only [hx,put_pair,put_cons,put_nil,List.length_append,List.length_cons,
    List.length_singleton,List.length_nil,wordCost,put_bit,sat.1.1]
  omega

theorem bareShelf (legal : InRange n h) (full : Full n h e) :
    (serialize (edgeShelf n h e)).length+1=entryCost n e := by
  have prep (u : Pattern) := shelfOne legal full u
  have cost : (payload (shelf n 1 h e)).length=4*(2*n+6) := by
    rw [listCost]
    simp only [shelf,inks,List.map_cons,List.map_nil,prep,List.sum_cons,
      List.sum_nil]
    omega
  rw [edgeShelf,put_pair,List.length_append,payloadCost,cost]
  rcases e with ⟨i,j⟩
  rw [put_pair,List.length_append,numberCost,numberCost]
  unfold entryCost
  dsimp only
  omega

theorem bothParts (shape : Padding.Shape p) (d : Layout p.1 a l)
    (legal : InRange p.1 h) (r : Bank) (sub : r ⊆ report p.1 1 h) :
    (payload r).length=((columns r).map (entryCost p.1)).sum ∧
    (payload (index a l p h r)).length=
      ((columns r).map (shelfCost p.1 (width a l p h) l)).sum := by
  induction r with
  | nil => exact ⟨rfl,rfl⟩
  | cons z rest ih =>
    obtain ⟨full,layout⟩ := (report_iff (by decide) legal).mp
      (sub (List.mem_cons_self ..))
    obtain ⟨first,second⟩ := ih (fun _ H => sub (List.mem_cons_of_mem _ H))
    have same : z=edgeShelf p.1 h z.1 := Prod.ext rfl layout
    have r : z::rest=[z]++rest := rfl
    rw [r,expandPacket,splitWire,splitWire,List.length_append,List.length_append,
      first,second,same,shelfLength shape d legal full]
    have size : (payload [edgeShelf p.1 h z.1]).length=entryCost p.1 z.1 := by
      simpa only [listCost,List.map_singleton,List.sum_singleton] using bareShelf legal full
    rw [size]
    simp only [columns,List.map_append,List.map_singleton,List.sum_append,
      List.sum_singleton,edgeShelf,and_self]

def place (a l : ℕ) (p : Source) (b : Ban) := location a l p (banKey a (names a) b)

theorem priced (a l : ℕ) (p : Source) (h : History) :
    (payload (signs a l p h)).length =
      (payload h).length+h.length+(h.map (place a l p)).sum := by
  induction h with
  | nil => rfl
  | cons b v ih =>
    rw [show b::v = [b]++v from rfl,signs,List.map_append,splitWire,splitWire,
      List.length_append,List.length_append]
    unfold signs at ih
    rw [ih]
    simp only [listCost,List.map_singleton,List.map_append,List.length_append,
      List.length_singleton,List.sum_append,List.sum_singleton,put_pair,
      List.length_append,numberCost,place]
    omega

def fixedCost (p : Source) (h : History) (g : Graph) :=
  let a := grid p.1
  let l := releases p.1
  let c := columns (report p.1 1 h)
  p.1+1 + ((payload h).length+1) + ((c.map (entryCost p.1)).sum+1) +
    (serialize g).length +
    (serialize (base a l p)).length +
    (serialize ((List.range l).map fun i => location a l p (releaseKey i))).length +
    (serialize ((List.range p.1).map fun i => location a l p (targetKey a i 1))).length +
    ((payload h).length+h.length+1) +
    (serialize (signs a l p (candidates p.1))).length +
    ((c.map (shelfCost p.1 (width a l p h) l)).sum+1)

private theorem packetParts (n : ℕ) (h : History) (r : Bank) (g : Graph)
    (z : Source) (ls ts : List ℕ) (ps all : List (Ban × ℕ)) (xx : List Example) :
    (serialize (n,h,r,g,z,ls,ts,ps,all,xx)).length =
      n+1 + (serialize h).length + (serialize r).length +
      (serialize g).length + (serialize z).length + (serialize ls).length +
      (serialize ts).length + (serialize ps).length + (serialize all).length +
      (serialize xx).length := by
  simp only [put_pair,List.length_append,numberCost,Nat.add_assoc]

theorem transmitSize (shape : Padding.Shape p) (ok : InRange p.1 h) (g : Graph) :
    (transmit (liveQuery p h g)).length = fixedCost p h g +
      (h.map (place (grid p.1) (releases p.1) p)).sum := by
  obtain ⟨bare,files⟩ := bothParts shape (square_layout shape) ok
    (report p.1 1 h) (by exact List.Subset.refl _)
  unfold transmit liveQuery inventory fixedCost
  dsimp only
  rw [packetParts,payloadCost h,payloadCost (report ..),bare,
    payloadCost (index ..),files,payloadCost (signs _ _ _ h),priced]
  omega

theorem sameGap (a l : ℕ) (p : Source) (i j : ℕ) (x : Bool) :
    place a l p ((i,j),(x,x))=place a l p ((i,j),(false,false))+3*x.toNat := by
  cases x
  · rfl
  · simp [place,location,banKey,address,Print.mark]
    omega

theorem cancelGap (a l : ℕ) (p : Source) (i j : ℕ) (x : Bool) :
    place a l p ((i,i+1),(!x,false)) + place a l p ((j,j+1),(x,false)) =
      place a l p ((i,i+1),(true,false)) + place a l p ((j,j+1),(false,false)) := by
  cases x
  · rfl
  · simp [place,location,banKey,address,Print.mark,startT,Nat.mul_add]
    omega

theorem historySlot (p : Source) (pre post : History) (b : Ban) (g : Graph) :
    let h := pre ++ [b] ++ post
    let t := transmit (liveQuery p h g)
    ∃ u v : Word, t=u ++ [b.2.2] ++ v ∧
      u.length = p.1+1+(payload pre).length+b.1.1+b.1.2+4 := by
  intro h t
  have start : ∃ z, t=serialize p.1 ++ (serialize h ++ z) := ⟨_,rfl⟩
  obtain ⟨z,eq⟩ := start
  rw [eq,listWire]
  dsimp only [h]
  rw [splitWire,splitWire]
  rcases b with ⟨⟨i,j⟩,x,y⟩
  have endBit :
      payload [(((i,j),(x,y)) : Ban)] =
        (true :: (serialize i ++ serialize j ++ [x])) ++ [y] := by
    simp only [payload,List.flatMap_singleton,put_pair,put_bit,List.append_assoc,
      List.cons_append,List.nil_append]
  rw [endBit]
  refine ⟨serialize p.1 ++ payload pre ++ (true :: (serialize i ++ serialize j ++ [x])),
    payload post ++ [false] ++ z, ?_, ?_⟩
  · simp only [List.append_assoc]
  · simp only [List.length_append,List.length_cons,List.length_singleton,
      numberCost,List.length_nil]
    omega

theorem selectOld (shape : Padding.Shape p) (g : Graph) {pre post : History}
    (b : Ban) (split : h = pre ++ [b] ++ post) (legal : InRange p.1 h)
    {D L j anchor : ℕ}
    (placeAt : p.1+1+(payload pre).length+b.1.1+b.1.2+4 = anchor+L*j)
    (cost : fixedCost p h g + (h.map (place (grid p.1) (releases p.1) p)).sum
      = D+L*j) :
    atRight (transmit (liveQuery p h g)) (D-1-anchor) = b.2.2 := by
  have size := (transmitSize shape legal g).trans cost
  subst h
  obtain ⟨u,v,eq,front⟩ := historySlot p pre post b g
  rw [eq] at size ⊢
  simp only [List.length_append,List.length_singleton] at size
  have bind : D-1-anchor=v.length := by omega
  rw [bind,atRight,List.reverse_append,List.reverse_append,List.reverse_singleton,
    bit,List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
  simp


theorem readQuartet (j : ℕ) (x : Literal) :
    (payload (quartet j x)).length=4*(x.1+2*j+12) := by
  rcases x with ⟨k,u⟩
  rw [listCost]
  simp only [quartet,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Strip.up,Strip.down,put_cons,put_nil,put_pair,put_bit,List.length_cons,
    List.length_append,List.length_nil,numberCost]
  omega

open TwoIndependentStripReadings in
theorem equalCost (i j : ℕ) (s e : Bool) :
    let z := ProgrammedMatchingStrip.code s e
    let x := peg i z
    let y := peg (i+1) (0-z)
    (payload (quartet j x ++ quartet (j+2) y)).length =
      4*(216*i+4*j+265) := by
  have shift : ∀ b c : Bool, let a := ProgrammedMatchingStrip.code b c
      3*(a+2).val + 3*((0-a)+2).val = 3 := by decide
  intro z x y
  have v := shift s e
  change 3*(z+2).val + 3*((0-z)+2).val = 3 at v
  rw [splitWire,List.length_append,readQuartet,readQuartet]
  dsimp only [x,y,peg,Strip.up]
  omega

def choose3 (a b s c d : Bool) := if s then !(c ^^ d) else a ^^ b

theorem multiplex :
    ∀ a b x y c d : Bool, ∃ z₁ z₂ z₃ : Bool,
      (z₁=true → z₂=true) ∧ (z₂=true → z₃=true) ∧
      ((z₁ ^^ choose3 a b y c d) = (a ^^ b)) ∧
      ((z₂ ^^ x) = (x ^^ y)) ∧ ((z₃ ^^ choose3 a b y c d) = (c ^^ d)) := by decide

#print axioms transmitSize
#print axioms selectOld
#print axioms equalCost
#print axioms multiplex
end SafeFind.Feedback
