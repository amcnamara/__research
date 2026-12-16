import SafeFindShape

namespace SafeFind.Padding

/-- Prefix flags start at zero and end at one. A rise is allowed only
at a true literal of that row. Only this implication is required. -/
def chain (p : Source) (i : ℕ) : Formula :=
  let l := row p i
  [(loc p i 0,false)] :: [(loc p i l.length,true)] ::
    (List.range l.length).map fun j =>
      [(loc p i (j+1),false),(loc p i j,true),lit l j]

def pack (p : Source) : Source :=
  (total (base p),(List.range p.2.length).flatMap (chain p))

def Shape (q : Source) :=
  (∃ t, 0<t ∧ q.1 = total t) ∧ q.2.length ≤ q.1 ∧
  (∀ l ∈ q.2, l.length ≤ 3) ∧ Well q

variable {p : Source} {l : Clause} {i j : ℕ}

theorem chain_size (hi : i < p.2.length) : (chain p i).length ≤ base p := by
  have h := span_bound hi
  simp only [chain,List.length_cons,List.length_map,List.length_range,base]
  omega

theorem compact (p : Source) : (pack p).2.length ≤ (pack p).1 := by
  unfold pack
  dsimp only
  rw [List.length_flatMap]
  have h := sum_cost (List.range p.2.length) (fun i => (chain p i).length)
    (base p) (fun i hi => chain_size (List.mem_range.mp hi))
  rw [List.length_range] at h
  have r : p.2.length ≤ base p := by unfold base; omega
  exact h.trans ((Nat.mul_le_mul_right _ r).trans
    ((Nat.le_add_left _ _).trans (large _)))

theorem chain_mem :
    l ∈ chain p i ↔ l = [(loc p i 0,false)] ∨ l = [(loc p i (row p i).length,true)] ∨
    ∃ j, j < (row p i).length ∧
      [(loc p i (j+1),false),(loc p i j,true),lit (row p i) j] = l := by
  simp only [chain,List.mem_cons,List.mem_map,List.mem_range]

theorem in_pack : l ∈ (pack p).2 ↔ ∃ i, i<p.2.length ∧ l ∈ chain p i := by
  simp only [pack,List.mem_flatMap,List.mem_range]

theorem packed_shape (well : Well p) : Shape (pack p) := by
  refine ⟨⟨base p,base_pos p,rfl⟩,compact p,?_,?_⟩
  · intro l hl
    obtain ⟨_,_,hc⟩ := in_pack.mp hl
    rcases chain_mem.mp hc with rfl|rfl|⟨_,_,rfl⟩ <;> simp
  intro l hl x hx
  obtain ⟨i,hi,hc⟩ := in_pack.mp hl
  rcases chain_mem.mp hc with rfl|rfl|⟨j,hj,rfl⟩
  · rw [List.mem_singleton.mp hx]
    exact loc_side hi (Nat.zero_le _)
  · rw [List.mem_singleton.mp hx]
    exact loc_side hi le_rfl
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · exact loc_side hi hj
    · exact loc_side hi hj.le
    · exact (well _ (row_mem hi) _ (lit_mem hj)).trans_le (wide p)

theorem chain.program {X : Type} [Wire X]
    {x1 : X → Source} {x2 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => chain (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : Source × ℕ => chain p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold chain
  find_prog

theorem pack.program {X : Type} [Wire X]
    {x1 : X → Source}
    (hx1 : Prog x1) :
    Prog (fun a => pack (x1 a)) := by
  refine Prog.seq (g:=fun p : Source => pack p) ?_ hx1
  unfold pack
  find_prog

end SafeFind.Padding
