import ReadingOneSignedTrial

/-! The two readings can share a fixed origin on the serialized packet.
The last edge must still be full. There is no condition on satisfiability
of the input clauses. -/

namespace SafeFind.Feedback
open Strip Print Raw

def endPair (n : ℕ) : Edge := (n-2,n-1)
def on : Pattern := (true,true)
variable {n a l j : ℕ} {p : Source} {h : History} {x : Word}

theorem edges_last (valid : Valid n (endPair n)) :
    ∃ u, edges n=u++[endPair n] := by
  have hi := valid.1
  simp only [endPair] at hi
  obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  unfold edges
  rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,
      List.range_succ,List.map_append,List.map_singleton,←List.append_assoc]
  exact ⟨_,rfl⟩

theorem lastBank (legal : InRange n h) (full : Full n h (endPair n)) :
    ∃ pre data x, report n 1 h = pre ++ [(endPair n, data ++ [(on,[x])])] ∧
    x ∈ words n 1 h [(endPair n,on)] := by
  obtain ⟨u,eq⟩ := edges_last full.1
  have ok := (filled_iff (s:=1) (by decide) legal full.1).mpr full
  have test := trial_sample legal full.1 on 1
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ((test.found (by decide)).mpr (full.2 on))
  have sz := exactlyOne test.limit hx
  rw [report,eq,List.map_append,List.map_singleton,List.filter_append]
  simp only [List.filter_cons,ok,if_true,List.filter_nil]
  let earlier : List Pattern := [(false,false),(false,true),(true,false)]
  refine ⟨(u.map (fun e => (e,shelf n 1 h e))).filter (fun z => filled z.2),
    earlier.map (fun c => (c,words n 1 h [(endPair n,c)])),x,?_,hx⟩
  rw [←sz]
  rfl

theorem lastIndex (legal : InRange n h) (full : Full n h (endPair n))
    (pos : 0<l) (p : Source) (a : ℕ) :
    ∃ pre x, index a l p h (report n 1 h) =
      pre ++ [((endPair n,on),x,l-1,presented a l p h (l-1) x)] ∧
    x ∈ words n 1 h [(endPair n,on)] := by
  obtain ⟨u,v,w,eq,hw⟩ := lastBank legal full
  obtain ⟨k,rfl⟩ : ∃ k, l=k+1 := ⟨l-1,by omega⟩
  rw [index,book,examples,eq,List.flatMap_append,List.flatMap_singleton]
  simp only [List.flatMap_append,List.flatMap_singleton,List.range_succ,
    List.map_append,List.map_singleton,←List.append_assoc]
  exact ⟨_,w,rfl,hw⟩

theorem tailData (q : Query) (l : List Example) (z : Example)
    (last : (inventory q).2.2.2.2.2.2.2.2.2=l++[z]) :
    ∃ pre, transmit q = pre ++ serialize z.2.2.2 ++ [false] := by
  let inv := inventory q
  rw [transmit]
  change ∃ pre, serialize (inv.1,inv.2.1,inv.2.2.1,inv.2.2.2.1,inv.2.2.2.2.1,
    inv.2.2.2.2.2.1,inv.2.2.2.2.2.2.1,inv.2.2.2.2.2.2.2.1,
    inv.2.2.2.2.2.2.2.2.1,inv.2.2.2.2.2.2.2.2.2)=_
  have suffix (v : List Example) :
      ∃ pre, serialize (v++[z])=pre ++ serialize z.2.2.2 ++ [false] := by
    induction v with
    | nil =>
      rw [List.nil_append,put_cons,put_nil]
      have eq : serialize z=serialize z.1 ++ (serialize z.2.1 ++
          (serialize z.2.2.1 ++ serialize z.2.2.2)) := rfl
      rw [eq]
      simp only [←List.append_assoc,←List.cons_append]
      exact ⟨_,rfl⟩
    | cons a l ih =>
      obtain ⟨b,e⟩ := ih
      rw [List.cons_append,put_cons,e]
      simp only [←List.append_assoc,←List.cons_append]
      exact ⟨_,rfl⟩
  obtain ⟨b,e⟩ := suffix l
  change inv.2.2.2.2.2.2.2.2.2=l++[z] at last
  simp only [put_pair,last,e,←List.append_assoc]
  exact ⟨_,rfl⟩
def atRight (v : Word) (k : ℕ) := bit v.reverse k

theorem right_read {p : Word} :
    atRight (p ++ serialize x ++ [false]) (2*(x.length-j))=bit x j := by
  have size (w : Word) : (serialize w).length=2*w.length+1 := by
    induction w with
    | nil => rfl
    | cons x xs ih =>
      rw [put_cons,put_bit,List.length_cons,List.length_cons,List.length_append,ih]
      simp; omega
  by_cases ok : j<x.length
  case neg =>
    rw [Nat.sub_eq_zero_of_le (by omega)]
    simp [atRight,bit,List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_lt ok)]
  have read (w : Word) (i : ℕ) (hi : i<w.length) :
      bit (serialize w) (2*i+1)=bit w i := by
    induction w generalizing i with
    | nil => simp at hi
    | cons x xs ih =>
      rw [put_cons,put_bit]
      cases i with
      | zero => rfl
      | succ i =>
        rw [show 2*(i+1)+1=2*i+1+1+1 by omega]
        simpa [bit] using ih i (by simpa using hi)
  rw [atRight,bit,List.getD_eq_getElem?_getD,List.getElem?_reverse]
  have e : (p++serialize x++[false]).length-1-2*(x.length-j) = p.length+(2*j+1) := by
    rw [List.length_append,List.length_append,size,List.length_singleton]; omega
  rw [e,List.getElem?_append_left (by rw [List.length_append,size]; omega),
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,←List.getD_eq_getElem?_getD]
  · exact read _ _ ok
  · rw [List.length_append,List.length_append,size]; omega

theorem completeLength {z : ℕ} (sat : Signed a l p x) (h : History) :
    (complete a l p h z x).length = (file a l p h z).1 := by
  have := (base_iff.mpr sat).1
  simp [complete,addBits,file,Raw.pin,this]

def pickup (q : Query) (j : ℕ) :=
  let a := grid q.1.1
  let l := releases q.1.1
  atRight (transmit q) (2*((file a l q.1 q.2.1 (l-1)).1-j))

def liveQuery (p : Source) (h : History) (g : Graph) : Query :=
  (p,h,report p.1 1 h,g)

theorem signedTaps (shape : Padding.Shape p)
    (legal : InRange p.1 h) (full : Full p.1 h (endPair p.1)) (g : Graph) :
    let a := grid p.1
    let l := releases p.1
    let read := pickup (liveQuery p h g)
    ∃ x, x ∈ words p.1 1 h [(endPair p.1,on)] ∧
    ∀ i, i<p.1 → ∀ j, j<p.1 → ∀ v : Bool,
      (read (probe (period a l p) i (rail (names a) (rename a (j,v)))) = true ↔
       (j,v) ∈ clauseAt p i) ∧
      read (location a l p (targetKey a j 1)) = bit x j := by
  let a := grid p.1
  let l := releases p.1
  have d : Layout p.1 a l := square_layout shape
  have lt : l-1<l := Nat.sub_lt d.positive (by decide)
  obtain ⟨pre,x,eq,mem⟩ := lastIndex legal full d.positive p a
  have ok := ((trial_sample legal full.1 on 1).sound x mem).1
  have sat := (earlier_signed shape d legal lt ok).1.printed
  obtain ⟨u,tail⟩ := tailData (liveQuery p h g) pre
    ((endPair p.1,on),x,l-1,presented a l p h (l-1) x) eq
  have atBit (k) : pickup (liveQuery p h g) k=bit (presented a l p h (l-1) x) k := by
    change atRight (transmit _) (2*((file a l p h (l-1)).1-k))=_
    rw [tail,←completeLength sat h]
    exact right_read
  refine ⟨x,mem,fun i hi j hj v => ?_⟩
  rw [atBit,atBit]
  exact sameTwoReads shape d legal lt ok (d.square ▸ hi) (d.square ▸ hj) v

theorem bankAnd {i : ℕ} {u v : Bool}
    (shape : Padding.Shape p) (legal : InRange p.1 h)
    (full : Full p.1 h (endPair p.1)) (g : Graph)
    (room : i+2<p.1) (away : separate i (endPair p.1))
    (one : ab i u ∈ h) (two : bc i v ∈ h)
    (rest : ∀ r ∈ h, r=ab i u ∨ r=bc i v ∨ separate i r.1) :
    pickup (liveQuery p h g)
      (location (grid p.1) (releases p.1) p (targetKey (grid p.1) (i+2) 1)) = (u && v) := by
  obtain ⟨x,mem,read⟩ := signedTaps shape legal full g
  exact (read (i+2) room (i+2) room true).2.trans
    (operated room legal full.1 away one two rest mem).2.2

#print axioms signedTaps
#print axioms bankAnd
end SafeFind.Feedback
