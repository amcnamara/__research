import SafeFindBank

/-! The sampler with cap one keeps the first word in coordinate order.
We use this on the recomputed bank, even if the printed input is dead. -/

namespace SafeFind.Feedback

def Earlier (n : ℕ) (v w : Word) : Prop :=
  ∃ i, i<n ∧ (∀ j, j<i → bit v j=bit w j) ∧ bit v i=false ∧ bit w i=true

variable {n i : ℕ} {l : List Word} {v w : Word} {t : Table}

theorem child {k : ℕ} (h : w ∈ grow k 1 t l) :
    ∃ x ∈ l, ∃ b : Bool, w=x++[b] := by
  have a := (List.mem_filter.mp (List.mem_of_mem_take h)).1
  rcases List.mem_append.mp a with m | m
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    exact ⟨x,hx,false,rfl⟩
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    exact ⟨x,hx,true,rfl⟩

theorem exactlyOne (a : l.length ≤ 1) (b : v ∈ l) : l=[v] := by
  cases l with
  | nil => simp at b
  | cons x xs =>
    have z : xs=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at a; omega)
    subst xs
    simp_all

theorem earliest (hi : i ≤ n)
    (choice : w ∈ advance seed next (n,1,stack n t) i)
    (test : Joint i (level n t i) v) : ¬ Earlier i v w := by
  induction i generalizing v w with
  | zero => simp [Earlier]
  | succ i ih =>
    rw [show advance seed next (n,1,stack n t) (i+1) =
          grow i 1 (level n t (i+1)) (advance seed next (n,1,stack n t) i) by rfl] at choice
    obtain ⟨x,hx,b,rfl⟩ := child choice
    obtain ⟨y,c,rfl,hy⟩ := split_word test
    rw [← level_succ hi] at hy
    have prev := each_level (n:=n) (c:=1) (Nat.le_of_succ_le hi) t
    have lx := (prev.sound x hx).1
    have ly := hy.1
    rintro ⟨j,hj,before,f,g⟩
    have agree (a) (ha : a<i) (aj : a<j) : bit y a=bit x a := by
      have e := before a aj
      rwa [bit_before (w:=y) (by omega : a<y.length),
        bit_before (w:=x) (by omega : a<x.length)] at e
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
    · rw [bit_before (by omega : j<y.length)] at f
      rw [bit_before (by omega : j<x.length)] at g
      exact ih (Nat.le_of_succ_le hi) hx hy
        ⟨j,h,fun a aj => agree a (by omega) aj,f,g⟩
    have eq : y=x := by
      apply List.ext_getElem (by omega)
      intro a ay ax
      simpa [bit,List.getD_eq_getElem?_getD,ay,ax] using agree a (by omega) (by omega)
    subst y
    rw [← lx,bit_end] at f g
    subst c
    subst b
    have first := (check_iff ..).mpr test
    rw [exactlyOne prev.limit hx] at choice
    simp [grow,possible,children,first] at choice

theorem firstTrial {h : History} {e : Edge} {p : Pattern}
    (ok : InRange n h) (he : Valid n e) (hw : w ∈ words n 1 h [(e,p)])
    (hv : Trial n h e p v) : ¬ Earlier n v w := by
  apply earliest (i:=n) (n:=n) (t:=instanceTable n h [(e,p)]) le_rfl hw
  rw [top,instance_iff ok (by simp [InRange,he])]
  exact ⟨hv.1,by simp [hv.2]⟩

#print axioms firstTrial

def ab (i : ℕ) (u : Bool) : Ban := ((i,i+1),!u,false)
def bc (i : ℕ) (v : Bool) : Ban := ((i+1,i+2),true,!v)
def separate (i : ℕ) (e : Edge) :=
  (e.1<i ∨ i+2<e.1) ∧ (e.2<i ∨ i+2<e.2)

def load (i : ℕ) (a b : Bool) (w : Word) : Word :=
  (List.range w.length).map fun j =>
    if j=i then false else if j=i+1 then a else if j=i+2 then a && b else bit w j

variable {h : History} {e : Edge} {p : Pattern} {a b : Bool}

theorem peek {m j : ℕ} (h : j<m) (f : ℕ → Bool) :
    bit ((List.range m).map f) j=f j := get_range_map h _ _

theorem untouched (he : separate i e) :
    observe (load i a b w) e = observe w e := by
  have one (j) (off : j<i ∨ i+2<j) : bit (load i a b w) j=bit w j := by
    by_cases lt : j<w.length
    · unfold load
      rw [peek lt]
      simp [show j≠i by omega, show j≠i+1 by omega, show j≠i+2 by omega]
    · simp [bit,List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt lt),
        show ((load i a b w)[j]?)=none from List.getElem?_eq_none (by simp [load]; omega)]
  exact Prod.ext (one e.1 he.1) (one e.2 he.2)

theorem operated (hi : i+2<n) (ok : InRange n h) (he : Valid n e)
    (away : separate i e)
    (one : ab i a ∈ h) (two : bc i b ∈ h)
    (rest : ∀ r ∈ h, r=ab i a ∨ r=bc i b ∨ separate i r.1)
    (hw : w ∈ words n 1 h [(e,p)]) :
    bit w i=false ∧ bit w (i+1)=a ∧ bit w (i+2)=(a && b) := by
  have sat := (trial_sample ok he p 1).sound w hw
  have hsize := sat.1.1
  let z := load i a b w
  have s : i+2<w.length := by omega
  have f : bit z i=false := by
    unfold z load
    rw [peek (show i<w.length by omega)]
    simp
  have g : bit z (i+1)=a := by
    unfold z load
    rw [peek (show i+1<w.length by omega)]
    simp
  have k : bit z (i+2)=(a && b) := by
    unfold z load
    rw [peek s]
    simp
  have alt : Trial n h e p z := by
    refine ⟨⟨by simp [z,load,hsize],?_⟩,(untouched away).trans sat.2⟩
    intro r hr
    rcases rest r hr with rfl|rfl|skip
    · simp [ab,observe,f,g]
    · simp only [bc,observe,g,k]
      cases a <;> cases b <;> decide
    · change observe (load i a b w) r.1 ≠ r.2
      rw [untouched skip]
      exact sat.1.2 r hr
  have d := firstTrial ok he hw alt
  have before (j) (hj : j<i) : bit z j=bit w j := by
    unfold z load
    rw [peek (show j<w.length by omega)]
    simp [show j≠i by omega, show j≠i+1 by omega, show j≠i+2 by omega]
  have x : bit w i=false := by
    cases h : bit w i
    · rfl
    · exact False.elim (d ⟨i,by omega,before,f,h⟩)
  have more (j) (hj : j<i+1) : bit z j=bit w j := by
    by_cases j0 : j=i
    · subst j
      exact f.trans x.symm
    exact before j (by omega)
  have y : bit w (i+1)=a := by
    have no := sat.1.2 _ one
    simp only [ab,observe,x] at no
    have lm (t : a=false) (u : bit w (i+1)=true) :=
      d ⟨i+1,by omega,more,g.trans t,u⟩
    cases eq : bit w (i+1) <;> cases a <;> simp_all
  refine ⟨x,y,?_⟩
  have plus (j) (hj : j<i+2) : bit z j=bit w j := by
    by_cases j0 : j=i+1
    · subst j
      exact g.trans y.symm
    exact more j (by omega)
  have no := sat.1.2 _ two
  simp only [bc,observe,y] at no
  have lm (t : (a && b)=false) (u : bit w (i+2)=true) :=
    d ⟨i+2,by omega,plus,k.trans t,u⟩
  cases eq : bit w (i+2) <;> cases a <;> cases b <;> simp_all

#print axioms operated
end SafeFind.Feedback
