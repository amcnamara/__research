import SafeFindPack

namespace SafeFind.Padding

def fires (w : Word) (l : Clause) (j : ℕ) :=
  bit w (lit l j).1 == (lit l j).2

def seen (w : Word) (l : Clause) (j : ℕ) :=
  (List.range j).any (fires w l)

def padBit (p : Source) (w : Word) (x : ℕ) :=
  if decide (x < p.1) then bit w x else
  (List.range p.2.length).any fun i =>
    (List.range ((row p i).length+1)).any fun j =>
      (loc p i j == x) && seen w (row p i) j

def pad (p : Source) (w : Word) :=
  (List.range (total (base p))).map (padBit p w)

def Hit (w : Word) (l : Clause) := ∃ u ∈ l, bit w u.1 = u.2

variable {p : Source} {w : Word} {l : Clause} {i j : ℕ}

theorem seen_next (w : Word) (l : Clause) (j : ℕ) :
    seen w l (j+1) = (seen w l j || fires w l j) := by
  simp [seen,List.range_succ]

theorem seen_last (w : Word) (l : Clause) : seen w l l.length = true ↔ Hit w l := by
  simp only [seen,fires,Hit,List.any_eq_true,List.mem_range,beq_iff_eq]
  constructor
  · rintro ⟨j,hj,hb⟩
    exact ⟨_,lit_mem hj,hb⟩
  · rintro ⟨u,hu,hb⟩
    obtain ⟨j,hj,eq⟩ := at_mem (0,false) hu
    exact ⟨j,hj,by rwa [show lit l j = u from eq]⟩

theorem orig_bit (hx : i < p.1) (w : Word) : bit (pad p w) i = bit w i := by
  unfold bit pad
  rw [get_range_map (hx.trans_le (wide p))]
  simp [padBit,hx,bit]

theorem flag_bit (hi : i < p.2.length) (hj : j ≤ (row p i).length) (w : Word) :
    bit (pad p w) (loc p i j) = seen w (row p i) j := by
  unfold bit pad
  rw [get_range_map (loc_side hi hj)]
  have notLow : ¬loc p i j < p.1 := by unfold loc; omega
  apply Bool.eq_iff_iff.mpr
  simp only [padBit,decide_eq_true_eq,notLow,↓reduceIte,List.any_eq_true,List.mem_range,
    Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨k,hk,r,hr,e,ok⟩
    obtain ⟨rfl,rfl⟩ := loc_unique ((Nat.le_of_lt_succ hr).trans_lt (span_bound hk))
      (hj.trans_lt (span_bound hi)) e
    exact ok
  · exact fun h => ⟨i,hi,j,Nat.lt_succ_of_le hj,rfl,h⟩

theorem rise_iff (v : Word) (p : Source) (i j : ℕ) :
    Hit v [(loc p i (j+1),false),(loc p i j,true),lit (row p i) j] ↔
      (bit v (loc p i (j+1)) = true →
        bit v (loc p i j) = true ∨ fires v (row p i) j = true) := by
  simp only [Hit,List.exists_mem_cons_iff,List.not_mem_nil, false_and, exists_false, or_false,fires,beq_iff_eq]
  cases bit v (loc p i (j+1)) <;> simp

theorem pad_good (g : Good p w) : Good (pack p) (pad p w) := by
  refine ⟨by simp [pack,pad],(packed_shape g.2.1).2.2.2,?_⟩
  intro l hl
  obtain ⟨i,hi,cl⟩ := in_pack.mp hl
  change Hit _ _
  rcases chain_mem.mp cl with rfl|rfl|⟨j,hj,rfl⟩
  · exact ⟨_,List.mem_singleton_self _,flag_bit hi (Nat.zero_le _) w⟩
  · exact ⟨_,List.mem_singleton_self _,(flag_bit hi le_rfl w).trans
      ((seen_last ..).mpr (g.2.2 _ (row_mem hi)))⟩
  · apply (rise_iff ..).mpr
    rw [flag_bit hi hj, flag_bit hi hj.le,seen_next,Bool.or_eq_true]
    have small := g.2.1 _ (row_mem hi) _ (lit_mem hj)
    unfold fires
    rw [orig_bit small]
    exact id

theorem fires.program {X : Type} [Wire X]
    {x1 : X → Word} {x2 : X → Clause} {x3 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => fires (x1 a) (x2 a) (x3 a)) := by
  refine Prog.seq (g:=fun p : Word × Clause × ℕ => fires p.1 p.2.1 p.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 hx3))
  unfold fires
  find_prog

theorem seen.program {X : Type} [Wire X]
    {x1 : X → Word} {x2 : X → Clause} {x3 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => seen (x1 a) (x2 a) (x3 a)) := by
  refine Prog.seq (g:=fun p : Word × Clause × ℕ => seen p.1 p.2.1 p.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 hx3))
  unfold seen
  find_prog

theorem padBit.program {X : Type} [Wire X]
    {x1 : X → Source} {x2 : X → Word} {x3 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => padBit (x1 a) (x2 a) (x3 a)) := by
  refine Prog.seq (g:=fun p : Source × Word × ℕ => padBit p.1 p.2.1 p.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 hx3))
  unfold padBit
  find_prog

theorem pad.program {X : Type} [Wire X]
    {x1 : X → Source} {x2 : X → Word}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => pad (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : Source × Word => pad p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold pad
  find_prog

end SafeFind.Padding
