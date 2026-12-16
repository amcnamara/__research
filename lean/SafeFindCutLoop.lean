import SafeFindContacts

namespace SafeFind.Raw
open Print Strip TwoIndependentStripReadings
local instance : Neg F := ⟨fun x => 0-x⟩

variable {s : Lineup} {p q : Levels} {v t : PairState} {c : List Column}
    {l : Trail} {w : Word} {k : ℕ}

theorem from_glue (g : Glued v t l) :
    l.map Prod.fst ++ [t] = [v] ++ l.map Print.next := by
  induction g with
  | start => rfl
  | move _ ih => rw [List.map_cons,List.cons_append,ih]; rfl

theorem to_glue (h : l.map Prod.fst ++ [t]=[v] ++ l.map Print.next) : Glued v t l := by
  induction l generalizing v with
  | nil =>
    obtain rfl : t=v := by simpa using h
    exact .start _
  | cons a l ih =>
    obtain ⟨u,b,y⟩ := a
    simp only [List.map_cons,List.cons_append,List.nil_append,List.cons.injEq] at h
    rw [←h.1]
    exact .move (ih h.2)

theorem to_link (a : p.length=s.length) (b : q.length=s.length) (e : c.length=s.length)
    (h : ∀ i, i<s.length → Fits (entry s i) (entry q i) ∧
      entry c i=unpack (entry s i) (entry p i) (entry q i)) : Linked s p q c := by
  induction s generalizing p q c with
  | nil =>
    simp only [List.length_nil,List.length_eq_zero_iff] at a b e
    subst p q c
    exact .nil
  | cons x s ih =>
    cases p with | nil => simp at a | cons u p =>
    cases q with | nil => simp at b | cons v q =>
    cases c with | nil => simp at e | cons m c =>
    obtain ⟨ok,eq⟩ := h 0 (by simp)
    change m=unpack x u v at eq
    subst m
    exact .cons ok (ih (by simpa using a) (by simpa using b) (by simpa using e)
      (fun i lt => h (i+1) (by simpa using lt)))

theorem to_original (size : w.length=108*l.length)
    (test : ∀ i, i<l.length → ColumnWord (entry l i) (block w i)) : Original l w := by
  induction l generalizing w with
  | nil =>
    have emp : w=[] := by simpa using size
    subst w
    exact .nil
  | cons a l ih =>
    rw [List.length_cons,Nat.mul_succ] at size
    have first : ColumnWord a (w.take 108) := by
      have b := test 0 (by simp)
      rwa [block,window,Nat.mul_zero,List.drop_zero] at b
    have tail : Original l (w.drop 108) := by
      refine ih (by rw [List.length_drop]; omega) ?_
      intro i lt
      have e := test (i+1) (by simpa using lt)
      rw [block,window,Nat.mul_succ,Nat.add_comm (108*i) 108,←List.drop_drop] at e
      exact e
    simpa using Original.add first tail

def arrow (k n : ℕ) (w : Word) (i : ℕ) (s : Spec) : Hop :=
  (longs w (back n 1 i),unpack s (out w (back n k i)) (out w i),longs w i)

def Routed (k : ℕ) (s : Lineup) (w : Word) :=
  w.length=108*s.length ∧ ∀ i, i<s.length → Fits (entry s i) (out w i) ∧
      ColumnWord (arrow k s.length w i (entry s i)) (block w i)

theorem routed (pos : 0<s.length) (le : k≤s.length) (ok : Spool k s w) :
    Routed k s w := by
  obtain ⟨j,x,l,sz,⟨p,q,a,h⟩,g,u⟩ := ok
  have same : l.length=s.length := by simpa using a.length.2.2
  have ln (i) (hi : i<s.length) : longs w i=Print.next (entry l i) :=
    (read_column (original_at u (by omega))).1
  have tap (i) (hi : i<s.length) : out w i=entry q i := by
    have eq := (linked_at a hi).2
    rw [entry_map _ (by omega)] at eq
    rw [(read_column (original_at u (show i<l.length by omega))).2, eq]
    rfl
  refine ⟨by rw [u.length,same],?_⟩
  intro i hi
  obtain ⟨fit,e⟩ := linked_at a hi
  rw [entry_map _ (by omega)] at e
  have prev := turn_out pos (by simp : [x].length=1)
    (by rw [List.length_map,same]) (from_glue g) hi
  rw [entry_map _ (by omega),entry_map _ (by rw [same]; exact back_lt pos hi)] at prev
  have eq : arrow k s.length w i (entry s i) = entry l i := by
    rw [arrow,tap i hi,tap _ (back_lt le hi),ln i hi,ln _ (back_lt pos hi),
      ←prev,← turn_out le sz a.length.1 h hi,←e]
    rfl
  exact ⟨(tap i hi).symm ▸ fit,eq.symm ▸ original_at u (show i<l.length by omega)⟩

#print axioms routed
end SafeFind.Raw
