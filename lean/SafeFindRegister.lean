import SafeFindTally

namespace SafeFind.Strip

theorem lookup_range {A : Type} {n i : ℕ} (h : i<n) (f : ℕ → A) (z : A) :
    ((List.range n).map f).getD i z = f i := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range h]

theorem defaulted {A : Type} {l : List A} {i : ℕ} (h : l.length ≤ i) (z : A) :
    l.getD i z = z := by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]

/-- z holds one. The negative literal on z pads an unsigned register with zeros. -/
def pin (z : ℕ) (l : Clause) (i : ℕ) := l.getD i (down z)
def sense (w : Word) (z : ℕ) (l : Clause) (i : ℕ) := read w (pin z l i)
def number (w : Word) (z : ℕ) (l : Clause) := tally (sense w z l) l.length
def Below (n : ℕ) (l : Clause) := ∀ x ∈ l, x.1 < n

def window (z : ℕ) (u : Clause) (j k : ℕ) : Clause :=
  (List.range k).map (fun i => pin z u (j+i))

variable {w : Word} {l r : Clause} {z i j n k m : ℕ}

theorem pin_map (h : i<n) (f : ℕ → Literal) (z : ℕ) :
    pin z ((List.range n).map f) i = f i := lookup_range h f _

theorem pin_window (hi : i<k) :
    pin z (window z l j k) i = pin z l (j+i) := pin_map hi _ _

@[simp] theorem len_window : (window z l j k).length = k := by simp [window]

theorem Below.extend (b : Below n l) (h : n ≤ m) : Below m l :=
  fun _ t => lt_of_lt_of_le (b _ t) h

theorem pin_ok (b : Below n l) (h : z<n) (i : ℕ) : (pin z l i).1 < n := by
  rcases lt_or_ge i l.length with lt|le
  · exact b _ (Padding.getD_mem lt _)
  · rw [pin,defaulted le]
    exact h

theorem below_map (f : ℕ → Literal) (h : ∀ i, i<k → (f i).1 < n) :
    Below n ((List.range k).map f) := by
  intro t ht
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
  exact h _ (List.mem_range.mp hi)

theorem below_window (b : Below n l) (h : z<n) (j k : ℕ) :
    Below n (window z l j k) := below_map _ (fun _ _ => pin_ok b h _)

theorem number_lt (w : Word) (z : ℕ) (l : Clause) : number w z l < 2^l.length :=
  tally_lt ..

theorem number_window (w : Word) (z : ℕ) (l : Clause) (j k : ℕ) :
    number w z (window z l j k) = tally (fun i => sense w z l (j+i)) k := by
  rw [number,len_window]
  apply tally_eq
  intro i hi
  simp only [sense,pin_window hi]

theorem number_pad (one : bit w z = true) (h : l.length ≤ k) :
    tally (sense w z l) k = number w z l := by
  refine pad_tally ?_ h
  intro i lo hi
  simp only [sense,pin,defaulted lo,down_read,one,Bool.not_true]

theorem low_window (h : l.length = j+k) :
    number w z (window z l 0 j) = number w z l % 2^j := by
  rw [number_window,number,h,low_bits]
  simp

theorem high_window (h : l.length = j+k) :
    number w z (window z l j k) = number w z l / 2^j := by
  rw [number_window,number,h,high_bits]

theorem pin.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → Clause} {x3 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => pin (x1 a) (x2 a) (x3 a)) := by
  refine Prog.seq (g:=fun p : ℕ × Clause × ℕ => pin p.1 p.2.1 p.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 hx3))
  unfold pin
  find_prog

theorem window.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → Clause} {x3 : X → ℕ} {x4 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) :
    Prog (fun a => window (x1 a) (x2 a) (x3 a) (x4 a)) := by
  refine Prog.seq (g:=fun p : ℕ × Clause × ℕ × ℕ => window p.1 p.2.1 p.2.2.1 p.2.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 (Prog.pair hx3 hx4)))
  unfold window
  find_prog

end SafeFind.Strip
