import SafeFindNetwork

namespace SafeFind.Strip

def gateRows (g : Gate) : Formula :=
  let z := g.1
  let x := g.2.2.1
  let y := g.2.2.2
  if g.2.1 then
    [[neg x,neg y,down z],[neg x,y,up z],[x,neg y,up z],[x,y,down z]]
  else [[down z,x,y],[up z,neg x],[up z,neg y]]

def Holds (w : Word) (l : Formula) := ∀ c ∈ l, Padding.Hit w c
def Sized (n : ℕ) (l : Formula) := ∀ c ∈ l, ∀ x ∈ c, x.1 < n
def Short (l : Formula) := ∀ c ∈ l, c.length ≤ 4

variable {n m : ℕ} {w : Word} {l r : Formula}

theorem hit_iff (w : Word) (c : Clause) :
    Padding.Hit w c ↔ ∃ k ∈ c, read w k = true := by
  simp [Padding.Hit,read]

@[simp] theorem hit_nil (w : Word) : ¬Padding.Hit w [] := by simp [Padding.Hit]

@[simp] theorem hit_single (w : Word) (x : Literal) : Padding.Hit w [x] ↔ read w x = true :=
  (hit_iff w [x]).trans (by simp)

theorem hit_cons (w : Word) (x : Literal) (c : Clause) :
    Padding.Hit w (x::c) ↔ read w x = true ∨ Padding.Hit w c := by
  rw [hit_iff,hit_iff]
  simp

@[simp] theorem holds_append : Holds w (l++r) ↔ Holds w l ∧ Holds w r := by
  simp only [Holds,List.forall_mem_append]

@[simp] theorem sized_append : Sized n (l++r) ↔ Sized n l ∧ Sized n r := by
  simp only [Sized,List.forall_mem_append]

@[simp] theorem short_append : Short (l++r) ↔ Short l ∧ Short r := by
  simp only [Short,List.forall_mem_append]

theorem bigger (le : n≤m) (h : Sized n l) : Sized m l :=
  fun c hc x hx => (h c hc x hx).trans_le le

theorem gate_law (w : Word) (g : Gate) : Holds w (gateRows g) ↔ Correct w g := by
  obtain ⟨i,b,x,y⟩ := g
  unfold Holds gateRows Correct value gate
  dsimp only
  cases b <;>
    simp only [Bool.false_eq_true,if_false,if_true,List.forall_mem_cons,List.not_mem_nil,
      IsEmpty.forall_iff,implies_true,and_true,hit_nil,hit_single,hit_cons,up_read,down_read,neg_read] <;>
    cases bit w i <;> cases read w x <;> cases read w y <;> decide

theorem gate_size {g : Gate} (h : g.1<n ∧ g.2.2.1.1 < g.1 ∧ g.2.2.2.1 < g.1) :
    Short (gateRows g) ∧ Sized n (gateRows g) := by
  obtain ⟨i,b,x,y⟩ := g
  dsimp only at h
  cases b <;> simp only [Short,gateRows,Sized, Bool.false_eq_true,if_false,if_true,
    List.forall_mem_cons,List.not_mem_nil, IsEmpty.forall_iff,implies_true,and_true] <;>
    simp [down,up,neg,h.1,h.2.1.trans h.1,h.2.2.trans h.1]

theorem gate_all (w : Word) (gs : Net) : Holds w (gs.flatMap gateRows) ↔ Tracks w gs := by
  simp only [Holds,List.forall_mem_flatMap,Tracks,← gate_law]

theorem all_sizes {gs : Net} (ok : Wired n gs) :
    Short (gs.flatMap gateRows) ∧ Sized (n+gs.length) (gs.flatMap gateRows) := by
  constructor
  · intro c h
    obtain ⟨g,hg,hc⟩ := List.mem_flatMap.mp h
    exact (gate_size (bounds ok hg)).1 c hc
  · intro c h
    obtain ⟨g,hg,hc⟩ := List.mem_flatMap.mp h
    exact (gate_size (bounds ok hg)).2 c hc

end SafeFind.Strip
