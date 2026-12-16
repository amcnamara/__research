import SafeFindReader

/-! A path statement with a converse. A miss on a satisfiable instance
requires an actual failed live call, with the original board, the original
list order and the same earlier answers. -/
namespace SafeFind.Trace

def Current (p : Source) (y : State) :=
  if y.1 then Live p y.2.1 else y.2.2 ≠ []

def Keeps (p : Source) (h : History) (g : Graph) (x : Reply) :=
  ∃ b, x = [b] ∧ b.1 ∈ g ∧ Live p (h++[b])

structure Asked (S D : Schedule) (rule : Rule) (p : Source)
    (i : ℕ) (h : History) (r : Bank) (g : Graph) : Prop where
  active : (run S D rule p i).1 = true
  past : (run S D rule p i).2.1 = h
  call : (issue S D p h).1 = true
  data : (issue S D p h).2.1 = (p,h,r,g)

def Paid (S D : Schedule) (rule : Rule) (p : Source) (i : ℕ) :=
  ∀ h r g, Asked S D rule p i h r g → Live p h → Keeps p h g (rule (p,h,r,g))

def Along (S D : Schedule) (rule : Rule) (p : Source) :=
  ∀ i, Paid S D rule p i

variable {p : Source} {h : History} {S D : Schedule} {rule : Rule}
  {i : ℕ} {r : Bank} {g : Graph} {w : Word} {b : Ban}

theorem before (later : Live p (h++[b])) : Live p h := by
  obtain ⟨x,⟨len,works⟩,good⟩ := later
  exact ⟨x,⟨len,fun y mem => works y (List.mem_append_left _ mem)⟩,good⟩

theorem checked_word {l : List Word} (has : verify p l ≠ [])
    (ok : ∀ x ∈ l, OpenAt p.1 h x) : Live p h := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ has
  exact ⟨x,ok x (List.mem_filter.mp (List.mem_of_mem_take hx)).1,
    (verify_checked p l).2 _ hx⟩

theorem ok_short {s : ℕ} (pos : 0<s) (ok : Legal p.1 h) {k : Batch}
    (rare : k ∈ short s (report p.1 s h)) :
    Current p (record h (inspect p k)) ↔ Live p h := by
  obtain ⟨_,all⟩ := complete_short pos ok.1 rare
  unfold inspect
  dsimp only
  split
  · rename_i none
    change Live p (h++[k.1]) ↔ _
    refine ⟨before,?_⟩
    rintro ⟨x,hx,good⟩
    have ne : observe x k.1.1 ≠ k.1.2 := fun eq =>
      verify_hit ((all x).mpr ⟨hx,eq⟩) good (List.isEmpty_iff.mp none)
    exact ⟨x,hx.snoc ne,good⟩
  · rename_i hit
    change verify p k.2 ≠ [] ↔ _
    exact ⟨fun present => checked_word present (fun x hx => ((all x).mp hx).1),
      fun _ z => hit (List.isEmpty_iff.mpr z)⟩

theorem local_only (pos : 0<S p.1) (ok : Legal p.1 h)
    (quiet : (issue S D p h).1 = false) :
    Current p (record h (issue S D p h).2.2) ↔ Live p h := by
  unfold issue arrange at quiet ⊢
  dsimp only at quiet ⊢
  split
  · rename_i empty
    have done := terminal_complete ok.1 (fun e => (column_iff pos ok.1 e).mpr)
      (List.isEmpty_iff.mp empty)
    change verify p (words p.1 (limit p.1 (D p.1)+1) h []) ≠ [] ↔ _
    refine ⟨fun found => checked_word found (fun x hx => (done x).mp hx),?_⟩
    rintro ⟨x,hx,good⟩
    exact verify_hit ((done x).mpr hx) good
  · rename_i busy
    rw [if_neg busy] at quiet
    split
    · rename_i absent
      rw [if_pos absent] at quiet
      contradiction
    · rename_i present
      apply ok_short pos ok
      revert present
      cases short (S p.1) (report p.1 (S p.1) h) <;> simp

theorem response (p : Source) (h : History) (g : Graph) (x : Reply) :
    Current p (record h (validate g x,[])) ↔ Keeps p h g x := by
  rcases validate_cases g x with ⟨none,bad⟩|⟨b,out,mem,test⟩
  · rw [none]
    exact ⟨fun hz => (hz rfl).elim,fun ⟨z,hz,hg,_⟩ => (bad ⟨z,hz,hg⟩).elim⟩
  · rw [test]
    change Live p (h++[b]) ↔ _
    refine ⟨fun live => ⟨b,out,mem,live⟩,?_⟩
    rintro ⟨z,hz,_,live⟩
    have eq : b=z := by simpa using out.symm.trans hz
    exact eq.symm ▸ live

theorem Asked.shape (pos : 0<S p.1) (ask : Asked S D rule p i h r g) :
    i < p.1.choose 2 ∧ h.length = i ∧ Ready (S p.1) (D p.1) p h r g := by
  have inv := invariant (p:=p) pos D rule i
  have ok := ask.past ▸ inv.legal
  have len := inv.current ask.active
  rw [ask.past] at len
  have bound := call_before_last (p:=p) (D:=D) pos ok ask.call
  obtain ⟨r',g',data,ready⟩ := public_call S D pos ok ask.call
  obtain ⟨rfl,rfl⟩ : r'=r ∧ g'=g := by simpa using data.symm.trans ask.data
  exact ⟨len ▸ bound,len,ready⟩

end SafeFind.Trace
