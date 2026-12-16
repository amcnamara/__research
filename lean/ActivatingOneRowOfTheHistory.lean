import MeasuringTheLastRows

/-! A rectangle of distinct legal writes. A column may include the
common off switch. Later path labels use a separate initial interval. -/

namespace SafeFind.Feedback

variable {n lo cut i j : ℕ} {h : History} {x : Word}

structure Sheet (n lo cut : ℕ) (h : History) (d : ℕ → ℕ → Bool) : Prop where
  form : ∀ c∈h, c.1.1 < c.1.2 ∧ c.1.2 < lo ∨
    (lo ≤ c.1.1 ∧ c.1.1 < cut ∧ cut ≤ c.1.2 ∧ c.1.2 < n-1 ∧
      c=cell c.1.2 c.1.1 (d c.1.2 c.1.1))

def Initial (lo : ℕ) (h : History) (x : Word) :=
  ∀ c∈h, c.1.2<lo → observe x c.1≠c.2

variable {d : ℕ → ℕ → Bool}

theorem Sheet.safe (board : Sheet n lo cut h d) (top : lo≤n) : InRange n h := by
  intro c hc
  rcases board.form c hc with ⟨l,r⟩|⟨_,a,b,k,_⟩
  · exact ⟨l,r.trans_le top⟩
  · exact ⟨a.trans_le b,by omega⟩

theorem Sheet.extendsWord (board : Sheet n lo cut h d)
    (pre : Initial lo h x) (f : ℕ → Bool) (same : ∀ k<lo, f k=bit x k)
    (assumeOn : ∀ r c, cell r c (d r c)∈h → lo≤c → c<cut →
        cut≤r → r<n-1 → f r=true → f c=d r c)
    (top : lo≤n) : OpenAt n h ((List.range n).map f) := by
  refine ⟨by simp, ?_⟩
  rintro ⟨⟨c,r⟩,u⟩ hc
  obtain ⟨lt,bnd⟩ := board.safe top _ hc
  change c<r at lt
  change r<n at bnd
  rw [observe,peek (lt.trans bnd),peek bnd]
  rcases board.form _ hc with ⟨_,less⟩|⟨a,b,m,k,w⟩
  · rw [same _ (lt.trans less),same _ less]
    exact pre _ hc less
  · change ((c,r),u)=((c,r),(!d r c,true)) at w
    have value : u=(!d r c,true) := congrArg Prod.snd w
    rw [value] at hc ⊢
    intro clash
    have key : f r=true := congrArg Prod.snd clash
    have v : f c=(!d r c) := congrArg Prod.fst clash
    rw [assumeOn r c hc a b m k key] at v
    cases eq : d r c <;> simp [eq] at v

def oneRow (lo cut n i : ℕ) (d : ℕ → ℕ → Bool) (x : Word)
    (column : ℕ) (data active z : Bool) (k : ℕ) :=
  if k<lo then bit x k else
  if k=n-1 then z else
  if k<cut then (if k=column then data else d i k)
  else (if k=i then active else false)

theorem Sheet.select (board : Sheet n lo cut h d)
    (pre : Initial lo h x) (row : cut≤i) (room : i<n-1)
    (size : lo≤cut) (unused : cell i j (d i j)∉h) (data active z : Bool) :
    OpenAt n h ((List.range n).map (oneRow lo cut n i d x j data active z)) := by
  apply board.extendsWord pre
  · intro k hk
    simp [oneRow,hk]
  · intro r c hc a b m k pos
    simp only [oneRow,if_neg (show ¬r<lo by omega),if_neg k.ne,if_neg (by omega : ¬r<cut)] at pos
    have same : r=i := by by_contra ne; simp [ne] at pos
    subst r
    have ne : c≠j := by intro eq; subst c; contradiction
    simp only [oneRow,if_neg (not_lt.mpr a),if_neg (by omega : c≠n-1),if_pos b,if_neg ne]
  · omega

theorem Sheet.mayWrite (board : Sheet n lo cut h d)
    (pre : Initial lo h x) (row : cut≤i) (room : i<n-1)
    (first : lo≤j) (col : j<cut) (unused : cell i j (d i j)∉h) :
    Full n h (j,i) := by
  refine ⟨⟨by change j<i; omega,by change i<n; omega⟩,?_⟩
  rintro ⟨v,w⟩
  refine ⟨_,board.select pre row room (by omega) unused v w false,?_⟩
  rw [observe,peek (by change j<n; omega),peek (by change i<n; omega)]
  simp [oneRow,not_lt.mpr first,not_lt.mpr row,room.ne,col,
    show j≠n-1 by omega,show ¬i<lo by omega]

theorem Sheet.available (board : Sheet n lo cut h d) (pre : Initial lo h x)
    (row : cut≤i) (room : i<n-1) (size : lo≤cut) :
    Full n h (i,n-1) := by
  have no : cell i i (d i i)∉h := by
    intro hc
    rcases board.form _ hc with ⟨lt,_⟩|⟨_,lt,_⟩
    · exact (Nat.lt_irrefl i) lt
    · exact (not_lt.mpr row) lt
  refine ⟨⟨room,by change n-1<n; omega⟩,?_⟩
  rintro ⟨a,z⟩
  refine ⟨_,board.select pre row room size no false a z,?_⟩
  rw [observe,peek (by change i<n; omega),peek (by change n-1<n; omega)]
  simp [oneRow,room.ne,not_lt.mpr row,show ¬i<lo by omega,show ¬n-1<lo by omega]

theorem Sheet.suffix (board : Sheet n lo cut h d) (pre : Initial lo h x)
    (row : cut≤i) (room : i<n-1) (size : lo≤cut) :
    lastRegion n h i := by
  refine ⟨board.available pre row room size,?_⟩
  intro e he
  obtain ⟨j,mem,rfl⟩ := List.mem_map.mp he
  have small := List.mem_range.mp (List.mem_of_mem_drop mem)
  obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp mem
  rw [List.getElem_drop,List.getElem_range] at eq
  exact board.available pre (by omega) small size

theorem member {e : Edge} (legal : InRange n h) (go : Full n h e) :
    e ∈ eligible n 0 (columns (report n 1 h)) := by
  let sel := (List.range n).filter fun i => decide (i=e.1 ∨ i=e.2)
  have le := go.1.1
  have hi := go.1.2
  have a : e.1∈sel := List.mem_filter.mpr ⟨List.mem_range.mpr (le.trans hi),by simp⟩
  have b : e.2∈sel := List.mem_filter.mpr ⟨List.mem_range.mpr hi,by simp⟩
  have mem := (column_iff (by decide : 0<1) legal e).mpr go
  refine (eligible_iff ..).mpr ⟨mem,sel,List.filter_sublist ..,?_,a,b⟩
  intro i hi
  have alt : i=e.1 ∨ i=e.2 := of_decide_eq_true (List.mem_filter.mp hi).2
  rcases alt with rfl|rfl
  · exact List.length_pos_of_mem (List.mem_filter.mpr ⟨b,(linked_iff ..).mpr (.inl mem)⟩)
  · exact List.length_pos_of_mem (List.mem_filter.mpr ⟨a,(linked_iff ..).mpr (.inr mem)⟩)

theorem Sheet.multiply {p : Source} {k : ℕ} {u v : Bool} (shape : Padding.Shape p)
    (board : Sheet p.1 lo cut h d) (pre : Initial lo h x)
    (row : cut≤i) (room : i<p.1-1) (size : lo≤cut)
    (first : cell i j u∈h) (second : cell i k v∈h) (before : j<k) (g : Graph) :
    fetch p h g i (Print.location (Strip.grid p.1) (Strip.releases p.1) p
      (productTap (Strip.grid p.1) j k)) = (u && v) :=
  rowProduct shape (board.safe (by omega)) (board.suffix pre row room size) g first second before

#print axioms member
#print axioms Sheet.multiply

/-- The same assignment can start with any physical path values below lo.
Switching off the rows makes the whole table, including written control
cells, transparent to the choice of column values. -/
theorem Sheet.off (board : Sheet n lo cut h d) (pre : Initial lo h x)
    (inactive : ∀ i, cut≤i → i<n-1 → bit x i=false) (hx : x.length=n) :
    OpenAt n h x := by
  refine ⟨hx,?_⟩
  intro c hc
  rcases board.form c hc with ⟨_,b⟩|⟨_,_,a,b,e⟩
  · exact pre _ hc b
  · have v : c.2.2=true := congrArg (fun t : Ban => t.2.2) e
    intro clash
    exact Bool.false_ne_true ((inactive _ a b).symm.trans ((congrArg Prod.snd clash).trans v))

def lock (q s t : Bool) : Prop :=
  (q,s)≠(true,false) ∧ (q,t)≠(true,true) ∧ (s,t)≠(true,false)

theorem locked (q s t : Bool) : lock q s t ↔ q=false ∧ (s,t)≠(true,false) := by
  unfold lock
  cases q <;> cases s <;> cases t <;> decide

theorem parking {q s t : ℕ} (active : OpenAt n h x)
    (close : lock (bit x q) (bit x s) (bit x t))
    (all : ∀ i, cut≤i → i<n-1 → cell i q true∈h) :
    ∀ i, cut≤i → i<n-1 → bit x i=false := by
  intro i a b
  have no := active.2 _ (all i a b)
  have fixed := ((locked ..).mp close).1
  change (bit x q,bit x i)≠(false,true) at no
  cases hi : bit x i <;> simp [hi,fixed] at *

#print axioms Sheet.off
#print axioms parking

#print axioms Sheet.mayWrite
end SafeFind.Feedback
