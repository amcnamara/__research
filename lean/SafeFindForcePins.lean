import SafeFindCountPins

/-! Each pin is four proper clauses on two otherwise unused bits.
No condition is placed on the values of these helpers. -/
namespace SafeFind.Raw
open Print Strip TwoIndependentStripReadings
local instance : Neg F := ⟨fun x => 0-x⟩

def quartet (j : ℕ) (x : Literal) : Formula :=
  [[x,Strip.down j,Strip.down (j+1)],[x,Strip.down j,Strip.up (j+1)],
   [x,Strip.up j,Strip.down (j+1)],[x,Strip.up j,Strip.up (j+1)]]

def force (n : ℕ) (l : List Literal) :=
  (List.range l.length).flatMap fun i => quartet (n+2*i) (entry l i)

def Within (n : ℕ) (l : List Literal) := ∀ x∈l, x.1<n

theorem four (w : Word) (i : ℕ) (x : Literal) :
    Holds w (quartet i x) ↔ bit w x.1=x.2 := by
  have test : ∀ a b c : Bool, ((a=true ∨ b=false ∨ c=false) ∧ (a=true ∨ b=false ∨ c=true) ∧
      (a=true ∨ b=true ∨ c=false) ∧ (a=true ∨ b=true ∨ c=true)) ↔ a=true := by decide
  simp only [quartet,Holds,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true,hit_cons,hit_nil,or_false,down_read,up_read,Bool.not_eq_true,test]
  simpa [Strip.read] using test (Strip.read w x) (bit w i) (bit w (i+1))

theorem forced (w : Word) (n : ℕ) (l : List Literal) :
    Holds w (force n l) ↔ Marked w l := by
  have u : Holds w (force n l) ↔ ∀ i ∈ List.range l.length,
      Holds w (quartet (n+2*i) (entry l i)) := by simp only [Holds,force,List.forall_mem_flatMap]
  rw [u]
  simp only [four]
  conv => rhs; rw [←mapped l]
  simp only [Marked,List.forall_mem_map]

theorem quartet_clean {j n : ℕ} {x : Literal} (a : x.1<j) (b : j+1<n) :
    Clean n (quartet j x) := by
  simp only [quartet,Clean,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true,List.length_cons,List.length_nil,List.map_cons,List.map_nil,
    Strip.down,Strip.up,List.nodup_cons,List.nodup_nil,Bool.false_eq_true]
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false,not_or,true_and,and_true]
  simp only [not_false_eq_true,and_true]
  omega

theorem force_size (n : ℕ) (l : List Literal) : (force n l).length=4*l.length :=
  chunk_len _ 4 (fun i => quartet (n+2*i) (entry l i)) (fun _ => rfl)

variable {n : ℕ} {l : List Literal} {w x : Word} {f : Formula}
theorem force_clean (ok : Within n l) : Clean (n+2*l.length) (force n l) := by
  intro r hr
  obtain ⟨i,hi,g⟩ := List.mem_flatMap.mp hr
  have small := List.mem_range.mp hi
  have e := ok (entry l i) (by rw [at_entry small]; exact List.getElem_mem _)
  exact quartet_clean (j:=n+2*i) (x:=entry l i) (by omega) (by omega) r g

theorem holds_suffix (ok : Sized w.length f) (x : Word) :
    Holds (w++x) f ↔ Holds w f := by
  constructor
  · intro all r hr
    obtain ⟨e,he,sat⟩ := all r hr
    exact ⟨e,he,by rwa [before (ok _ hr _ he)] at sat⟩
  · intro all r hr
    obtain ⟨e,he,sat⟩ := all r hr
    exact ⟨e,he,by rw [before (ok _ hr _ he),sat]⟩

theorem mark_suffix (ok : Within w.length l) (x : Word) :
    Marked (w++x) l ↔ Marked w l := by
  exact ⟨fun all e he => (before (ok e he)).symm.trans (all e he),
    fun all e he => (before (ok e he)).trans (all e he)⟩

theorem padded (ok : Clean n f) (inNames : Within n l) :
    Good (n+2*l.length,f++force n l) w ↔
    ∃ a b, w=a++b ∧ b.length=2*l.length ∧ a.length=n ∧ Holds a f ∧ Marked a l := by
  have clean : Clean (n+2*l.length) (f++force n l) :=
    clean_append.mpr ⟨ok.up (by omega),force_clean inNames⟩
  have same (a b : Word) (len : a.length=n) :
      Holds (a++b) (f++force n l) ↔ Holds a f ∧ Marked a l := by
    rw [holds_append,forced,holds_suffix (by rw [len]; exact ok.sized),
      mark_suffix (by rw [len]; exact inNames)]
  constructor
  · rintro ⟨hw,_,hit⟩
    change w.length=n+2*l.length at hw
    have size : (w.take n).length=n := by rw [List.length_take]; omega
    refine ⟨_,_,(List.take_append_drop n w).symm,by rw [List.length_drop]; omega,size,
      (same _ (w.drop n) size).mp ?_⟩
    rw [List.take_append_drop]
    exact hit
  · rintro ⟨a,b,rfl,sz,len,g,h⟩
    exact ⟨by rw [List.length_append,sz,len],clean.sized,(same a b len).mpr ⟨g,h⟩⟩

#print axioms padded
end SafeFind.Raw
