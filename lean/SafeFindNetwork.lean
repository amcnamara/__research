import SafeFindSettlement

/-! Networks have the strip printer's two gate types. An address
is zero based. A positive literal at an address reads the bit. -/
namespace SafeFind.Strip

abbrev Gate := ℕ × Bool × Literal × Literal
abbrev Net := List Gate

def up (i : ℕ) : Literal := (i,true)
def down (i : ℕ) : Literal := (i,false)
def neg (x : Literal) : Literal := (x.1,!x.2)
def read (w : Word) (x : Literal) := bit w x.1 == x.2

def gate (x y : Literal) (t : Bool) (w : Word) :=
  if t then !(read w x == read w y) else read w x || read w y

def value (w : Word) (g : Gate) := gate g.2.2.1 g.2.2.2 g.2.1 w

def push (w : Word) (g : Gate) := w ++ [value w g]
def execute (w : Word) (l : Net) := l.foldl push w

def Next (n : ℕ) (g : Gate) := g.1 = n ∧ g.2.2.1.1 < n ∧ g.2.2.2.1 < n

def Wired : ℕ → Net → Prop
  | _, [] => True
  | n, g::gs => Next n g ∧ Wired (n+1) gs

def Correct (w : Word) (g : Gate) := bit w g.1 = value w g
def Tracks (w : Word) (l : Net) := ∀ g ∈ l, Correct w g

variable {n i : ℕ} {g : Gate} {l l' : Net} {w : Word}

@[simp] theorem up_read (w : Word) (n : ℕ) : read w (up n) = bit w n := by simp [read,up]

@[simp] theorem down_read (w : Word) (n : ℕ) : read w (down n) = !bit w n := by simp [read,down]

@[simp] theorem neg_read (w : Word) (x : Literal) : read w (neg x) = ! read w x := by
  simp only [read,neg]
  cases bit w x.1 <;> cases x.2 <;> rfl

@[simp] theorem exec_nil (w : Word) : execute w [] = w := rfl

theorem exec_cons (w : Word) (g : Gate) (l : Net) :
    execute w (g::l) = execute (push w g) l := rfl

@[simp] theorem exec_size (w : Word) (l : Net) :
    (execute w l).length = w.length + l.length := by
  induction l generalizing w with
  | nil => simp
  | cons g l ih =>
    rw [exec_cons,ih]
    simp only [push,List.length_append,List.length_cons,List.length_nil]
    omega

theorem before {l t : Word} (h : i < l.length) : bit (l++t) i = bit l i := by
  rw [bit,bit,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_left h]

theorem unchanged (h : i < w.length) (l : Net) :
    bit (execute w l) i = bit w i := by
  induction l generalizing w with
  | nil => rfl
  | cons g l ih =>
    have big : i < (push w g).length := by simp [push]; omega
    rw [exec_cons,ih big]
    exact before h

theorem exec_correct (wired : Wired w.length l) : Tracks (execute w l) l := by
  induction l generalizing w with
  | nil => simp [Tracks]
  | cons g l ih =>
    obtain ⟨⟨hg,hx,hy⟩,hl⟩ := wired
    have len : (push w g).length = w.length + 1 := by simp [push]
    have next : Wired (push w g).length l := len.symm ▸ hl
    rw [exec_cons]
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · have old (j : ℕ) (hj : j<w.length) : bit (execute (push w u) l) j = bit w j :=
        (unchanged (by rw [len]; omega : j < (push w u).length) _).trans (before hj)
      unfold Correct value gate read
      rw [hg,unchanged (by rw [len]; omega),old _ hx,old _ hy]
      simp only [bit,push,List.getD_eq_getElem?_getD,List.getElem?_append_right le_rfl,
        Nat.sub_self,List.getElem?_cons_zero,Option.getD_some]
      rfl
    · exact ih next u hu

theorem Wired.append (a : Wired n l) (b : Wired (n+l.length) l') :
    Wired n (l++l') := by
  induction l generalizing n with
  | nil => exact b
  | cons g l ih =>
    refine ⟨a.1,ih a.2 ?_⟩
    rwa [show n+1+l.length=n+(g::l).length by simp; omega]

theorem bounds (a : Wired n l) (h : g ∈ l) :
    g.1 < n+l.length ∧ g.2.2.1.1 < g.1 ∧ g.2.2.2.1 < g.1 := by
  induction l generalizing n with
  | nil => simp at h
  | cons x l ih =>
    rw [List.length_cons]
    rcases List.mem_cons.mp h with rfl|h
    · obtain ⟨e,b,c⟩ := a.1
      omega
    · obtain ⟨e,b,c⟩ := ih a.2 h
      omega

theorem Wired.layers {u : ℕ → Net} {d : ℕ} (r : ℕ)
    (size : ∀ j, j<r → (u j).length = d) (hw : ∀ j, j<r → Wired (n+d*j) (u j)) :
    ((List.range r).flatMap u).length = d*r ∧ Wired n ((List.range r).flatMap u) := by
  induction r with
  | zero => simp [Wired]
  | succ r ih =>
    obtain ⟨len,wire⟩ := ih (fun j h => size j (by omega)) (fun j h => hw j (by omega))
    rw [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.length_append,len,size r (by omega),Nat.mul_succ]
    exact ⟨rfl,wire.append (by rw [len]; exact hw _ (by omega))⟩

theorem tracks_left (h : Tracks w (l++l')) : Tracks w l :=
  fun g m => h g (List.mem_append_left _ m)
theorem tracks_right (h : Tracks w (l++l')) : Tracks w l' :=
  fun g m => h g (List.mem_append_right _ m)
theorem tracks_layer {u : ℕ → Net} {r : ℕ} (h : Tracks w ((List.range r).flatMap u))
    (hi : i<r) : Tracks w (u i) :=
  fun g m => h g (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,m⟩)

end SafeFind.Strip
