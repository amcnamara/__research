import SafeFindForcePins

/-! Signed unshuffled files. The public base has all upper pins already
padded. Appending measurements needs just two further bits per literal. -/
namespace SafeFind.Raw
open Print Strip TwoIndependentStripReadings
local instance : Neg F := ⟨fun x => 0-x⟩

def base (a l : ℕ) (p : Source) : Source :=
  let s := plans a l p
  let n := 108*s.length
  (n+2*(pegs s).length, shell (period a l p) s ++ force n (pegs s))

def needs (a l : ℕ) (p : Source) (h : History) (j : ℕ) : List Literal :=
  ((List.range l).filter fun i => decide (i ≠ j)).map (fun i => Strip.up (location a l p (releaseKey i))) ++
  h.map (fun b => Strip.down (location a l p (banKey a (names a) b)))

def pin (p : Source) (m : List Literal) : Source := (p.1+2*m.length,p.2++force p.1 m)
def addBits (w : Word) (m : List Literal) := w ++ (List.range (2*m.length)).map fun _ => false

variable {a l j : ℕ} {p : Source} {h : History} {w : Word} {m : List Literal}

theorem extent (a l : ℕ) (p : Source) :
    period a l p ≤ (plans a l p).length ∧ 3 ≤ (plans a l p).length := by
  have high := room a l p
  have len := active a l p
  have e := Nat.mul_le_mul_left (3*period a l p) len
  rw [plans,row_length high]
  omega

theorem base_clean (a l : ℕ) (p : Source) : Clean (base a l p).1 (base a l p).2 :=
  clean_append.mpr ⟨(shell_clean (extent a l p).1 (extent a l p).2).up (Nat.le_add_right ..),
    force_clean (pegs_in _)⟩

theorem issued_rows (a l : ℕ) (p : Source) :
    (base a l p).2.length=180*(plans a l p).length + 4*(pegs (plans a l p)).length := by
  simp only [base,List.length_append,shell_size,force_size]

theorem base_iff : Good (base a l p) w ↔ Signed a l p w := by
  have parts := extent a l p
  have held := shell_clean parts.1 parts.2
  rw [base,padded held (pegs_in _),helpers_count]
  simp only [Signed,body_iff (room a l p) (List.ne_nil_of_length_pos (active a l p)),plans]

theorem inside {t : Tap} (ok : Interior (names a) t) :
    location a l p t < (base a l p).1 := by
  have raw := slot_limit (room a l p) ok (printed a l p).length
  apply Nat.lt_of_lt_of_le raw
  change _ ≤ 108*(plans a l p).length+_
  rw [plans,row_length (room ..),chart,frame_length]
  exact Nat.le_trans (Nat.le_of_eq (Nat.mul_assoc ..)) (Nat.le_add_right ..)

theorem needs_safe (layout : Layout p.1 a l) (legal : InRange p.1 h) :
    Within (base a l p).1 (needs a l p h j) := by
  intro u mem
  rcases List.mem_append.mp mem with left|right
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp left
    exact inside (release_in layout (List.mem_range.mp (List.mem_filter.mp hi).1))
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp right
    exact inside (ban_in (a:=a) (layout.square ▸ legal _ hb))

theorem current : Good (base a l p) w ∧ Marked w (needs a l p h j) ↔ Match a l p h j w := by
  rw [base_iff]
  simp only [needs,Marked,List.forall_mem_append,List.forall_mem_map,List.forall_mem_filter,
    List.mem_range,decide_eq_true_eq,Strip.up,Strip.down]
  exact ⟨fun x => ⟨x.1,x.2.1,x.2.2⟩,fun x => ⟨x.printed,x.zeros,x.history⟩⟩

theorem pin_clean (ok : Clean p.1 p.2) (safe : Within p.1 m) :
    Clean (pin p m).1 (pin p m).2 :=
  clean_append.mpr ⟨ok.up (Nat.le_add_right ..),force_clean safe⟩

theorem pin_iff (ok : Clean p.1 p.2) (safe : Within p.1 m) :
    Good (pin p m) w ↔
    ∃ x y, w=x++y ∧ y.length=2*m.length ∧ Good p x ∧ Marked x m := by
  rw [pin,padded ok safe]
  exact ⟨fun ⟨x,y,e,len,sz,hit,h⟩ => ⟨x,y,e,len,⟨sz,ok.sized,hit⟩,h⟩,
    fun ⟨x,y,e,len,⟨sz,_,hit⟩,h⟩ => ⟨x,y,e,len,sz,hit,h⟩⟩

theorem dossier (layout : Layout p.1 a l) (legal : InRange p.1 h) :
    Good (pin (base a l p) (needs a l p h j)) w ↔
    ∃ x y, w=x++y ∧ y.length=2*(needs a l p h j).length ∧ Match a l p h j x := by
  rw [pin_iff (p:=base a l p) (base_clean _ _ _) (needs_safe (j:=j) layout legal)]
  simp only [current]

#print axioms base_clean
#print axioms current
#print axioms dossier
end SafeFind.Raw
