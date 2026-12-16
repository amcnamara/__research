import SafeFindUnused

namespace SafeFind.Longest
open Trials

variable {p : Source} {h : History} {i : ℕ}

theorem lead {e : Edge} {b : Shelf} {r : Bank}
    (legal : Legal p.1 h) (eq : report p.1 1 h=(e,b)::r) :
    (issue S D p h).1=true ∧ move S D first p h=([ban e],[]) := by
  let g := eligible p.1 0 (columns (report p.1 1 h))
  have edge : e ∈ columns (report p.1 1 h) := by simp [columns,eq]
  have valid := ((column_iff (by decide : 0<1) legal.1 _).mp edge).1
  have pick : e∈g := available _ _ _ edge valid
  have active : issue S D p h=(true,(p,h,(e,b)::r,g),[],[]) := by
    have ne : g.isEmpty=false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem pick)
    change arrange 1 0 _ _ _ _ = _
    unfold arrange
    dsimp only [S]
    unfold g at ne ⊢
    rw [ne,no_short legal,eq]
    rfl
  refine ⟨by rw [active],?_⟩
  rw [move,act,active,if_pos rfl]
  change (validate g (first (p,h,(e,b)::r,g)),[]) = _
  rw [first_reply _ _ _ _ _ _ valid,valid_reply (b:=ban e) pick]

theorem asking (previous : Negative h) (legal : Legal p.1 h) (lt : h.length<p.1.choose 2) :
    (issue S D p h).1=true ∧ ∃ e, move S D first p h=([ban e],[]) := by
  obtain ⟨⟨e,b⟩,r,eq⟩ := List.exists_cons_of_ne_nil (nonempty previous legal lt)
  exact ⟨(lead (p:=p) legal eq).1,e,(lead (p:=p) legal eq).2⟩

theorem carried (small : i ≤ p.1.choose 2) :
    (run S D first p i).1=true ∧ Negative (run S D first p i).2.1 := by
  induction i with
  | zero => exact ⟨rfl,by simp [Negative]⟩
  | succ j ih =>
    obtain ⟨live,all⟩ := ih (by omega)
    have valid := invariant (p:=p) (S:=S) (by exact Nat.zero_lt_one) D first j
    obtain ⟨e,took⟩ := (asking all valid.legal (by rw [valid.current live]; omega)).2
    rw [run_succ,step]
    dsimp only
    rw [if_pos live,took]
    refine ⟨rfl,?_⟩
    change Negative ((run S D first p j).2.1++[ban e])
    intro a ha
    rcases List.mem_append.mp ha with known|last
    · exact all a known
    rw [List.mem_singleton.mp last]
    rfl

theorem every_call (p : Source) (i : ℕ) :
    due S D first p i=true ↔ i<p.1.choose 2 := by
  constructor
  · exact fun ask => (request_trace Nat.zero_lt_one ask).1
  intro lt
  obtain ⟨live,all⟩ := carried (p:=p) lt.le
  have valid := invariant (p:=p) (S:=S) Nat.zero_lt_one D first i
  exact (Bool.and_eq_true ..).mpr ⟨live,(asking all valid.legal (by rw [valid.current live]; exact lt)).1⟩

def dead (n : ℕ) : Source := (n,[[]])
theorem impossible (n : ℕ) : ¬∃ x, Good (dead n) x := by
  rintro ⟨x,_,_,yes⟩
  obtain ⟨l,hl,_⟩ := yes [] (by simp [dead])
  contradiction

theorem dead_ceiling (n : ℕ) :
    let q := Padding.pack (dead n)
    Padding.Shape q ∧ ¬Raw.HasWord q [] ∧
      (∀ i, due S D first q i=true ↔ i<q.1.choose 2) ∧
      solve S D first q=[] ∧ Trace.findWord S D Raw.transmit fixed timing (dead n)=[] := by
  intro q
  have well : Well (dead n) := by simp [Well,dead]
  have shape : Padding.Shape q := Padding.packed_shape well
  have no : ¬∃ x, Good q x := by
    rintro ⟨x,hx⟩
    exact impossible n ⟨_,Padding.pull_good well hx⟩
  have legal : InRange q.1 [] := by simp [InRange]
  refine ⟨shape,?_,every_call _,rejects Nat.zero_lt_one D first no,original_no _ _ (impossible n)⟩
  rwa [Raw.has_iff shape legal,Trace.remaining shape legal,live_start]

#print axioms dead_ceiling
end SafeFind.Longest
