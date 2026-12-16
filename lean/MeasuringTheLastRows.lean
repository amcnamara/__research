import ComparingTwoEarlierSites

/-! Exact number of trailing bits following a row in the high block.
Charge each list marker, pin pad, release number and signed example. -/

namespace SafeFind.Feedback
open Strip Print Raw
variable {n i j z a l : ℕ} {p : Source} {h : History} {e : Edge}
  {x w : Word} {u : Pattern}

def payload {A} [Wire A] (xs : List A) := xs.flatMap fun t => true::serialize t

theorem listWire {A} [Wire A] (xs : List A) :
    serialize xs=payload xs ++ [false] := rfl

theorem splitWire {A} [Wire A] (xs ys : List A) :
    payload (xs++ys)=payload xs ++ payload ys := List.flatMap_append

theorem listCost {A} [Wire A] (xs : List A) :
    (payload xs).length=(xs.map (fun x => (serialize x).length+1)).sum := by
  simp [payload,List.length_flatMap]

theorem wordCost (w : Word) : (serialize w).length=2*w.length+1 := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [put_cons,put_bit,List.length_cons,List.length_cons,List.length_append,ih]
    simp; omega

theorem numberCost (n : ℕ) : (serialize n).length=n+1 := by simp [put_num,digits]

theorem dropRelease (lt : j<l) :
    ((List.range l).filter fun i => decide (i≠j)).length=l-1 := by
  induction l with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ,List.filter_append,List.length_append]
    by_cases eq : j=k
    · subst j
      have all : (List.range k).filter (fun i => decide (i≠k))=List.range k :=
        List.filter_eq_self.mpr fun _ h => decide_eq_true (Nat.ne_of_lt (List.mem_range.mp h))
      rw [all]; simp
    · rw [ih (by omega),List.filter_cons_of_pos (by simpa using Ne.symm eq)]
      simp; omega

def width (a l : ℕ) (p : Source) (h : History) :=
  (base a l p).1+2*(l-1+h.length)

theorem long (sat : Signed a l p w) (lt : j<l) (h : History) :
    (complete a l p h j w).length=width a l p h := by
  rw [completeLength sat]
  simp only [width,file,Raw.pin,needs,List.length_append,List.length_map,dropRelease lt]

def recordCost (n W : ℕ) (e : Edge) (j : ℕ) := e.1+e.2+2*n+2*W+j+8
def pileCost (n W l : ℕ) (e : Edge) :=
  ((List.range l).map (recordCost n W e)).sum
def shelfCost (n W l : ℕ) (e : Edge) := 4*pileCost n W l e

theorem recordLength (hx : x.length=n) (hw : w.length=z) (u : Pattern)
    (j : ℕ) (e : Edge) :
    (serialize (((e,u),x,j,w):Example)).length+1=recordCost n z e j := by
  rcases u with ⟨b,c⟩
  rcases e with ⟨v,f⟩
  simp only [put_pair,List.length_append,numberCost,wordCost,put_bit,List.length_singleton,
        hx,hw,recordCost]
  omega

def bundle (a l : ℕ) (p : Source) (h : History) (e : Edge) (u : Pattern) (x : Word) :
    List Example := (List.range l).map fun j => ((e,u),x,j,presented a l p h j x)

theorem bundleLength (shape : Padding.Shape p) (d : Layout p.1 a l)
    (legal : InRange p.1 h) (ok : OpenAt p.1 h x) (e : Edge) (u : Pattern) :
    (payload (bundle a l p h e u x)).length=pileCost p.1 (width a l p h) l e := by
  rw [listCost,bundle,List.map_map,pileCost]
  congr 1
  apply List.map_congr_left
  intro r hr
  have lt := List.mem_range.mp hr
  have sat := (earlier_signed shape d legal lt ok).1.printed
  exact recordLength ok.1 (long sat lt h) u r e

def edgeShelf (n : ℕ) (h : History) (e : Edge) := (e,shelf n 1 h e)
def exhibit (a l : ℕ) (p : Source) (h : History) (e : Edge) (u : Pattern) :=
  (words p.1 1 h [(e,u)]).flatMap (bundle a l p h e u)

theorem only (legal : InRange n h) (full : Full n h e) (u : Pattern) :
    ∃ x, words n 1 h [(e,u)]=[x] ∧ Trial n h e u x := by
  have test := trial_sample legal full.1 u 1
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ((test.found (by decide)).mpr (full.2 u))
  exact ⟨x,exactlyOne test.limit hx,test.sound _ hx⟩

theorem exhibitCost (shape : Padding.Shape p) (d : Layout p.1 a l)
    (legal : InRange p.1 h) (full : Full p.1 h e) (u : Pattern) :
    (payload (exhibit a l p h e u)).length=pileCost p.1 (width a l p h) l e := by
  obtain ⟨x,hx,sat⟩ := only legal full u
  rw [exhibit,hx,List.flatMap_singleton]
  exact bundleLength shape d legal sat.1 e u

theorem expandPacket (p : Source) (a l : ℕ) (h : History) (r b : Bank) :
    index a l p h (r++b)=index a l p h r ++ index a l p h b := by
  simp only [index,book,examples,List.flatMap_append,List.map_append]

theorem expandShelf (p : Source) (a l : ℕ) (h : History) (e : Edge) :
    index a l p h [edgeShelf p.1 h e] =
      inks.flatMap (exhibit a l p h e) := by
  simp [index,book,examples,edgeShelf,shelf,List.map_flatMap,List.flatMap_map,
    Function.comp_def]
  rfl

theorem shelfLength (shape : Padding.Shape p) (d : Layout p.1 a l)
    (legal : InRange p.1 h) (full : Full p.1 h e) :
    (payload (index a l p h [edgeShelf p.1 h e])).length =
      shelfCost p.1 (width a l p h) l e := by
  rw [expandShelf,inks]
  simp only [List.flatMap_cons,List.flatMap_nil,splitWire,List.length_append,
    exhibitCost shape d legal full,List.append_nil,shelfCost]
  omega

def afterEdges (n i : ℕ) :=
  ((List.range (n-1)).drop (i+1)).map fun j => (j,n-1)

def lastRegion (n : ℕ) (h : History) (i : ℕ) :=
  Full n h (i,n-1) ∧ ∀ e ∈ afterEdges n i, Full n h e

theorem tailEdges (hi : i<n-1) :
    ∃ ini, edges n=ini ++ ((i,n-1)::afterEdges n i) := by
  have cut : List.range (n-1) = (List.range (n-1)).take i ++
      (i :: (List.range (n-1)).drop (i+1)) := by
    conv_lhs => rw [←List.take_append_drop i (List.range (n-1))]
    rw [List.drop_eq_getElem_cons (show i < (List.range (n-1)).length by simpa),List.getElem_range]
  obtain ⟨m,rfl⟩ : ∃ m,n=m+1 := ⟨n-1,by omega⟩
  simp only [Nat.add_sub_cancel] at cut
  rw [edges,List.range_succ,List.flatMap_append,List.flatMap_singleton]
  have q := congrArg (List.map (fun t => (t,m))) cut
  rw [List.map_append,List.map_cons] at q
  rw [q,←List.append_assoc]
  exact ⟨_,rfl⟩

theorem region (legal : InRange n h) (go : lastRegion n h i) :
    ∃ pre, report n 1 h = pre ++ [edgeShelf n h (i,n-1)] ++
      (afterEdges n i).map (edgeShelf n h) := by
  obtain ⟨pre,eq⟩ := tailEdges go.1.1.1
  have ok (e : Edge) (f : Full n h e) :
      filled (edgeShelf n h e).2=true := (filled_iff (by decide) legal f.1).mpr f
  have rest : ((afterEdges n i).map (edgeShelf n h)).filter (fun z => filled z.2) =
      (afterEdges n i).map (edgeShelf n h) := by
    apply List.filter_eq_self.mpr
    exact List.forall_mem_map.mpr fun e he => ok e (go.2 e he)
  change ∃ pre, ((edges n).map (edgeShelf n h)).filter _ = _
  rw [eq,List.map_append,List.filter_append,List.map_cons,
      List.filter_cons,if_pos (ok _ go.1),rest]
  simp only [List.append_assoc,List.singleton_append]
  exact ⟨_,rfl⟩

theorem regionLength {f : List Edge} (shape : Padding.Shape p) (d : Layout p.1 a l)
    (legal : InRange p.1 h) (full : ∀ e∈f, Full p.1 h e) :
    (payload (index a l p h (f.map (edgeShelf p.1 h)))).length =
      (f.map (shelfCost p.1 (width a l p h) l)).sum := by
  induction f with
  | nil => rfl
  | cons e es ih =>
    rw [List.forall_mem_cons] at full
    rw [List.map_cons,List.map_cons,List.sum_cons,
        ←List.singleton_append,expandPacket,splitWire,List.length_append,
        shelfLength shape d legal full.1,ih full.2]

theorem shiftRead (x tail : Word) (k : ℕ) (pos : 0<k) :
    atRight (x ++ tail ++ [false]) (tail.length + k)=atRight (x++[false]) k := by
  obtain ⟨j,rfl⟩ : ∃ j,k=j+1 := ⟨k-1,by omega⟩
  rw [atRight,atRight,List.reverse_append,List.reverse_append,List.reverse_append]
  change bit (false::(tail.reverse++x.reverse)) _ = bit (false::x.reverse) _
  rw [← Nat.add_assoc]
  simpa [bit] using Print.past tail.reverse x.reverse j

def suffixSize (p : Source) (a l : ℕ) (h : History) (i : ℕ) :=
  ((afterEdges p.1 i).map (shelfCost p.1 (width a l p h) l)).sum

theorem endsWith (q : Query) :
    ∃ pre, transmit q = pre ++ payload (inventory q).2.2.2.2.2.2.2.2.2 ++ [false] := by
  let r := inventory q
  change ∃ pre, serialize (r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1,
    r.2.2.2.2.2.1,r.2.2.2.2.2.2.1,r.2.2.2.2.2.2.2.1,
    r.2.2.2.2.2.2.2.2.1,r.2.2.2.2.2.2.2.2.2)=_
  have e := listWire r.2.2.2.2.2.2.2.2.2
  simp only [put_pair,e,←List.append_assoc]
  exact ⟨_,rfl⟩

theorem shelfEnd (legal : InRange p.1 h) (full : Full p.1 h e)
    (pos : 0<l) (a : ℕ) :
    ∃ b x, index a l p h [edgeShelf p.1 h e] =
      b ++ [((e,on),x,l-1,presented a l p h (l-1) x)] ∧ Trial p.1 h e on x := by
  obtain ⟨x,hx,sat⟩ := only legal full on
  obtain ⟨k,rfl⟩ : ∃ k,l=k+1 := ⟨l-1,by omega⟩
  rw [expandShelf,show inks=[(false,false),(false,true),(true,false),on] from rfl]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,exhibit,hx,
    List.flatMap_singleton,bundle,List.range_succ,List.map_append,List.map_singleton,
    ←List.append_assoc]
  exact ⟨_,x,rfl,sat⟩

theorem slotOf (shape : Padding.Shape p)
    (legal : InRange p.1 h) (go : lastRegion p.1 h i) (g : Graph) :
    let a := grid p.1
    let l := releases p.1
    ∃ pre x tail, transmit (liveQuery p h g) =
      pre ++ serialize (presented a l p h (l-1) x) ++ tail ++ [false] ∧
      List.length tail=suffixSize p a l h i ∧ Trial p.1 h (i,p.1-1) on x := by
  let a := grid p.1
  let l := releases p.1
  have d : Layout p.1 a l := square_layout shape
  obtain ⟨pre,eq⟩ := endsWith (liveQuery p h g)
  change transmit (liveQuery p h g) = pre ++ payload (index a l p h (report p.1 1 h)) ++
    [false] at eq
  obtain ⟨b,hb⟩ := region legal go
  obtain ⟨u,x,hx,sat⟩ := shelfEnd legal go.1 d.positive a
  rw [hb,expandPacket,expandPacket,hx,splitWire,splitWire,splitWire] at eq
  have word (c : Edge × Pattern) (v : Word) (j : ℕ) (t : Word) :
      payload [(c,v,j,t)] = (true::(serialize c ++ serialize v ++ serialize j)) ++ serialize t := by
    simp [payload,put_pair]
  rw [word] at eq
  simp only [←List.append_assoc] at eq
  exact ⟨_,x,_,eq,regionLength shape d legal go.2,sat⟩

def fetch (p : Source) (h : History) (g : Graph) (i j : ℕ) :=
  let a := grid p.1
  let l := releases p.1
  atRight (transmit (liveQuery p h g)) (suffixSize p a l h i + 2*(width a l p h-j))

def cell (i j : ℕ) (b : Bool) : Ban := ((j,i),(!b,true))

theorem stored {r : ℕ} {u : Bool} (pin : Trial n h (i,r) on w)
    (entry : cell i j u∈h) : bit w j=u := by
  have fixed : bit w i=true := congrArg Prod.fst pin.2
  have bad := pin.1.2 _ entry
  change (bit w j,bit w i)≠(!u,true) at bad
  rw [fixed] at bad
  cases u <;> cases e : bit w j <;> simp_all

def productTap (a j k : ℕ) : Tap := (startT a j,startT a k,2)

/-- One earlier assignment in the ordered bank reads two prior replies.
The offset uses only the row, column pair, dimensions and turn. -/
theorem rowProduct {k : ℕ} {u v : Bool} (shape : Padding.Shape p)
    (legal : InRange p.1 h) (go : lastRegion p.1 h i) (g : Graph)
    (u0 : cell i j u∈h) (v0 : cell i k v∈h) (jk : j<k) :
    fetch p h g i (location (grid p.1) (releases p.1) p
      (productTap (grid p.1) j k)) = (u && v) := by
  let a := grid p.1
  let l := releases p.1
  have d : Layout p.1 a l := square_layout shape
  have last : l-1<l := Nat.sub_lt d.positive (by decide)
  obtain ⟨pre,x,tail,eq,len,pin⟩ := slotOf shape legal go g
  have info := emitted (j:=l-1) shape d legal pin.1 (.inl last)
  have see := fills shape d info.rows
  have hj : j<sites a := d.square ▸ Nat.lt_trans (legal _ u0).1 (legal _ u0).2
  have hk : k<sites a := d.square ▸ Nat.lt_trans (legal _ v0).1 (legal _ v0).2
  have aj := target_bound hj
  have ak := target_bound hk
  have yes : Interior (names a) (productTap a j k) := by
    simp only [Interior,productTap]
    unfold startT at *
    omega
  have atCol : location a l p (productTap a j k) < width a l p h :=
    Nat.lt_of_lt_of_le (Raw.inside yes) (Nat.le_add_right _ _)
  have len2 : (presented a l p h (l-1) x).length=width a l p h :=
    long see.printed last h
  unfold fetch
  dsimp only
  rw [eq,←len,shiftRead _ _ _ (by change 0<2*(width a l p h-location a l p (productTap a j k)); omega),
      ←len2,right_read]
  change bit (complete a l p h (l-1) (expand a l p (Strip.emit a l (l-1) x)))
    (location a l p (productTap a j k)) = _
  rw [prev_bit see.printed yes,Bool.eq_iff_iff,see.literal _ yes]
  have size := lift_size (l:=l) (j:=l-1) (v:=x) d.pos
  simp only [fires,productTap,Strip.emit]
  rw [first_pos (by rw [size]; omega),first_pos (by rw [size]; omega),
    lift_first hj,lift_first hk,stored pin u0,stored pin v0]
  cases u <;> cases v <;> decide

#print axioms rowProduct

#print axioms shelfLength
#print axioms slotOf
end SafeFind.Feedback
