import SafeFindOffsets

namespace SafeFind.Raw
open Print Strip TwoIndependentStripReadings
local instance : Neg F := ⟨fun x => 0-x⟩

def longs (w : Word) (i : ℕ) := (long w (108*i),long w (108*i+54))
def out (w : Word) (i : ℕ) := short w (108*i+54)
def block (w : Word) (i : ℕ) := window w (108*i) 108

variable {i o : ℕ} {w : Word} {x y z t : F} {u : Hop} {l : Trail}

theorem read_site (h : Site x y z t (window w o 54)) :
    long w o=z ∧ short w o=t := by
  have fit : o+54≤w.length := by
    have := site_size h
    rw [window,List.length_take,List.length_drop] at this
    omega
  obtain ⟨a,b,c,d,e,f,eq,ha,hb,_,_,_,_,like,pulse,_⟩ := h
  rw [show 54=9+45 by decide,divide] at eq
  simp only [List.append_assoc] at eq
  obtain ⟨aa,tail⟩ := List.append_inj eq ((size_window (show o+9≤w.length by omega)).trans ha.1.symm)
  rw [show 45=9+36 by decide,divide] at tail
  have bb := List.append_inj_left tail ((size_window
    (show o+9+9≤w.length by omega)).trans hb.1.symm)
  rw [←aa,window_fan] at like
  rw [←bb,window_fan] at pulse
  rw [long,short,like,pulse,select_ok,select_ok,remove2]
  exact ⟨rfl,rfl⟩

theorem read_column (ok : ColumnWord u (block w i)) :
    longs w i=Print.next u ∧ out w i=(col u).2.2.2.2 := by
  have fit := (valid_column ok).2.1
  rw [block,window,List.length_take,List.length_drop] at fit
  obtain ⟨⟨a,b⟩,⟨e,f,d,p,q⟩,X,Y⟩ := u
  obtain ⟨m,x,y,h,lo,hi⟩ := ok
  rw [block,show 108=54+54 by decide,divide] at h
  obtain ⟨rfl,rfl⟩ := List.append_inj h
    ((size_window (show (54+54)*i+54≤w.length by omega)).trans (site_size lo).symm)
  exact ⟨Prod.ext (read_site lo).1 (read_site hi).1,(read_site hi).2⟩

theorem original_at (h : Original l w) (lt : i<l.length) : ColumnWord (entry l i) (block w i) := by
  induction h generalizing i with
  | nil => simp at lt
  | @add a l u v h j ih =>
    have sz := (valid_column h).2.1
    cases i with
    | zero =>
      have first : block (u++v) 0=u := by
        simp only [block,window,Nat.mul_zero,List.drop_zero]
        rw [←sz,List.take_left]
      rw [first]
      exact h
    | succ i =>
      have later : block (u++v) (i+1)=block v i := by
        simp only [block,window,Nat.mul_succ,Nat.add_comm (108*i) 108,
          ← List.drop_drop (j:=108) (i:=108*i)]
        rw [show List.drop 108 (u++v) = v by rw [←sz,List.drop_left]]
      rw [later]
      exact ih (by simpa using lt)

theorem linked_at {s : Lineup} {p q : Levels} {c : List Column}
    (h : Linked s p q c) (lt : i<s.length) :
    Fits (entry s i) (entry q i) ∧ entry c i=unpack (entry s i) (entry p i) (entry q i) := by
  induction h generalizing i with
  | nil => simp at lt
  | cons ok _ ih =>
    cases i with
    | zero => exact ⟨ok,rfl⟩
    | succ i => exact ih (by simpa using lt)

end SafeFind.Raw
