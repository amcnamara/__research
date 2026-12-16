import SafeFindRails

/-! A fixed path through a row keeps a running OR. Other paths can
drop a raised flag, but every interior of a positive complementary
row has a forced value. -/
namespace SafeFind.Strip

def enabled (r : Row) (i : ℕ) := r.2.any (fun j => i == j)
def prefixFlag (v : Word) (r : Row) (k : ℕ) :=
  r.2.any (fun i => decide (i < k) && bit v i == r.1)

def Transmits (v : Word) (r : Row) (x : ℕ → Bool) :=
  ∀ i, i<v.length → x (i+1)=true → x i=true ∨ enabled r i=true ∧ bit v i=r.1

def Runs (v : Word) (r : Row) (x : ℕ → Bool) :=
  x 0=false ∧ x v.length=true ∧ Transmits v r x

variable {r : Row} {v : Word} {x : ℕ → Bool} {n i j k : ℕ} {p : Formula}

theorem enabled_iff (r : Row) (i : ℕ) : enabled r i = true ↔ i∈r.2 := by
  simp [enabled]

theorem prefix_iff (v : Word) (r : Row) (k : ℕ) :
    prefixFlag v r k = true ↔ ∃ i∈r.2, i < k ∧ bit v i=r.1 := by
  simp [prefixFlag]

theorem prefix_succ (v : Word) (r : Row) (i : ℕ) :
    prefixFlag v r (i+1) = (prefixFlag v r i || (enabled r i && bit v i == r.1)) := by
  apply Bool.eq_iff_iff.mpr
  rw [prefix_iff,Bool.or_eq_true,prefix_iff,Bool.and_eq_true,enabled_iff,beq_iff_eq]
  constructor
  · rintro ⟨j,hj,lt,e⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with h|rfl
    · exact .inl ⟨j,hj,h,e⟩
    · exact .inr ⟨hj,e⟩
  · rintro (⟨j,hj,lt,e⟩|⟨hj,e⟩)
    · exact ⟨j,hj,by omega,e⟩
    · exact ⟨i,hj,by omega,e⟩

theorem choose_flags (b : ∀ i∈r.2, i < v.length) (h : OnRow v r) :
    Runs v r (prefixFlag v r) := by
  obtain ⟨i,hi,e⟩ := h
  refine ⟨by simp [Bool.eq_false_iff,prefix_iff],
    (prefix_iff ..).mpr ⟨i,hi,b _ hi,e⟩,?_⟩
  intro t _
  rw [prefix_succ,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  exact id

theorem forward (go : Runs v r x) (hk : k ≤ v.length) (h : x k=true) :
    ∃ i∈r.2, i < k ∧ bit v i=r.1 := by
  induction k with
  | zero => simp [go.1] at h
  | succ k ih =>
    rcases go.2.2 k hk h with e|⟨u,e⟩
    · obtain ⟨i,m,t,b⟩ := ih (by omega) e
      exact ⟨i,m,by omega,b⟩
    · exact ⟨k,(enabled_iff ..).mp u,by omega,e⟩

theorem later_hit (go : Runs v r x) (hk : k≤v.length) (h : x k=false) :
    ∃ i∈r.2, k ≤ i ∧ bit v i=r.1 := by
  suffices t : ∀ j, k≤j → j≤v.length → x j=true → ∃ i∈r.2, k≤i ∧ bit v i=r.1 from
    t _ hk le_rfl go.2.1
  intro j
  induction j with
  | zero => intro e _ z; rw [show k=0 by omega,z] at h; contradiction
  | succ j ih =>
    intro e b z
    rcases Nat.lt_or_eq_of_le e with lt|eq
    · rcases go.2.2 j b z with y|⟨u,d⟩
      · exact ih (by omega) (by omega) y
      · exact ⟨_,(enabled_iff ..).mp u,by omega,d⟩
    · simp [eq,z] at h

theorem forced (ok : Covers n (frame n p) v) (hi : i<n)
    (go : Runs v (dual n i true) x) (lo : i<k) (upTo : k ≤ n+i) :
    x k = bit v i := by
  have sz := ok.1
  have le : k ≤ v.length := by omega
  have ne := forced_complement ok hi
  cases e : x k with
  | true =>
    obtain ⟨j,m,lt,d⟩ := forward go le e
    rcases List.mem_cons.mp m with rfl|m
    · exact d.symm
    · rw [List.mem_singleton.mp m] at lt
      omega
  | false =>
    obtain ⟨j,m,lt,d⟩ := later_hit go le e
    rcases List.mem_cons.mp m with rfl|m
    · omega
    · rw [List.mem_singleton.mp m,ne] at d
      change (!bit v i) = true at d
      rw [Bool.not_eq_true'] at d
      exact d.symm

theorem row_value (go : Runs v r x) : OnRow v r := by
  obtain ⟨i,m,_,e⟩ := forward go le_rfl go.2.1
  exact ⟨i,m,e⟩

open TwoIndependentStripReadings

theorem live_visit (go : Runs v r x) (hi : i<v.length) :
    pass (ProgrammedMatchingStrip.flag r.1 (x i))
      (ProgrammedMatchingStrip.test r.1 (enabled r i) (bit v i) (bit v i))
      (ProgrammedMatchingStrip.flag r.1 (x (i+1))) := by
  rw [ProgrammedMatchingStrip.physical]
  refine ⟨rfl,?_⟩
  cases e : x (i+1)
  · exact .inl rfl
  · exact .inr ⟨rfl,go.2.2 i hi e⟩

theorem enabled.program {X : Type} [Wire X]
    {x1 : X → Row} {x2 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => enabled (x1 a) (x2 a)) := by
  have localCode : Prog (fun p : Row × ℕ => enabled p.1 p.2) := by
    unfold enabled
    find_prog
  exact via2 enabled localCode hx1 hx2

theorem prefixFlag.program {X : Type} [Wire X]
    {x1 : X → Word} {x2 : X → Row} {x3 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => prefixFlag (x1 a) (x2 a) (x3 a)) := by
  have localCode : Prog (fun p : Word × Row × ℕ => prefixFlag p.1 p.2.1 p.2.2) := by
    unfold prefixFlag
    find_prog
  exact via3 prefixFlag localCode hx1 hx2 hx3

end SafeFind.Strip
