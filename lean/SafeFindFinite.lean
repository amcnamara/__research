import SafeFindStacks

/-! No growing call stack is implicit in the control list. Enumerate
every reachable program counter before any input is chosen. -/
namespace SafeFind.Stacks

def labels : Cmd → PC → List PC
  | .skip,r => [.skip::r]
  | .put i b,r => [.put i b::r]
  | .seq p q,r => (.seq p q::r)::(labels p (q::r) ++ labels q r)
  | .read i p q,r => (.read i p q::r)::(labels p r ++ labels q r)
  | .spin i p,r => (.spin i p::r)::labels p (.spin i p::r)

theorem begin_label (p : Cmd) (r : PC) : p::r ∈ labels p r := by
  cases p <;> simp [labels]

theorem inside (p : Cmd) (r a : PC) (m : Memory) (h : a∈labels p r) :
    (tick (a,m)).1 ∈ labels p r ∨ (tick (a,m)).1=r := by
  induction p generalizing r with
  | skip => simp only [labels,List.mem_singleton] at h; subst a; exact .inr rfl
  | put => simp only [labels,List.mem_singleton] at h; subst a; exact .inr rfl
  | seq p q x y =>
    simp only [labels,List.mem_cons,List.mem_append] at h ⊢
    rcases h with rfl|h|h
    · exact .inl (.inr (.inl (begin_label ..)))
    · rcases x _ h with g|e
      · exact .inl (.inr (.inl g))
      · exact .inl (.inr (.inr (e ▸ begin_label ..)))
    · rcases y _ h with g|e
      · exact .inl (.inr (.inr g))
      · exact .inr e
  | read i p q x y =>
    simp only [labels,List.mem_cons,List.mem_append] at h ⊢
    rcases h with rfl|h|h
    · rw [tick]
      cases pop i m with
      | none => exact .inl (.inl rfl)
      | some k =>
        rcases k with ⟨bit,u⟩
        cases bit
        · exact .inl (.inr (.inr (begin_label ..)))
        · exact .inl (.inr (.inl (begin_label ..)))
    · rcases x _ h with g|e
      · exact .inl (.inr (.inl g))
      · exact .inr e
    · rcases y _ h with g|e
      · exact .inl (.inr (.inr g))
      · exact .inr e
  | spin i p ih =>
    simp only [labels,List.mem_cons] at h ⊢
    rcases h with rfl|h
    · rw [tick]
      cases pop i m with
      | none => exact .inl (.inl rfl)
      | some k =>
        rcases k with ⟨bit,u⟩
        cases bit
        · exact .inr rfl
        · exact .inl (.inr (begin_label ..))
    · exact .inl (or_comm.mp (ih _ h))

def control (p : Cmd) : List PC := []::labels p []

theorem closed (p : Cmd) (r : PC) (m : Memory) (h : r∈control p) :
    (tick (r,m)).1∈control p := by
  rcases List.mem_cons.mp h with rfl|h
  · exact List.mem_cons_self
  · exact List.mem_cons.mpr (or_comm.mp (inside p _ _ m h))

theorem finite (p : Cmd) (n : ℕ) (m : Memory) :
    (run n ([p],m)).1∈control p := by
  induction n with
  | zero => exact List.mem_cons_of_mem _ (begin_label ..)
  | succ n ih =>
    rw [add]
    exact closed p _ _ ih

#print axioms finite
end SafeFind.Stacks
