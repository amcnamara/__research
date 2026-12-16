import SafeFindBitMachine
import SafeFindComparable

/-! If a machine actually halts then appending data to its input
preserves the run and appends exactly that suffix to its output.
A pop on an empty stack would stick and cannot occur in such a run. -/
namespace SafeFind.Stacks

def moreBits (z : Bits) (m : Memory) : Memory := (m.1++z,m.2)
def under (z : Bits) (s : State) : State := (s.1,moreBits z s.2)

theorem pop_under {b : Bool} {m r : Memory} {i : Port} (z : Bits)
    (h : pop i m=some (b,r)) :
    pop i (moreBits z m)=some (b,moreBits z r) := by
  obtain ⟨_|⟨x,t⟩,l,u⟩ := m
  all_goals cases i <;> simp only [pop,moreBits,Option.map_eq_some_iff,Prod.mk.injEq] at h ⊢
  all_goals obtain ⟨v,g,rfl,e⟩ := h
  all_goals subst r; simp_all

theorem tick_under (z : Bits) (s : State) :
    tick s=s ∨ tick (under z s)=under z (tick s) := by
  obtain ⟨_|⟨c,p⟩,m⟩ := s
  · exact Or.inl rfl
  cases c with
  | skip | seq => exact Or.inr rfl
  | put i b => cases i <;> exact Or.inr rfl
  | read i _ _ | spin i _ =>
    cases h : pop i m with
    | none => left; rw [tick,h]
    | some x =>
      obtain ⟨b,r⟩ := x
      right
      cases b <;> simp [tick,under,h,pop_under z h]

theorem stuck {s : State} (h : tick s=s) (k : ℕ) : run k s=s := by
  induction k with
  | zero => rfl
  | succ _ ih => rw [run,h,ih]

theorem beyond {s : State} {k : ℕ} {m : Memory} (z : Bits) (h : run k s=([],m)) :
    run k (under z s)=([],moreBits z m) := by
  induction k generalizing s with
  | zero => rw [run] at h; subst s; rfl
  | succ k ih =>
    rcases tick_under z s with f|f
    · rw [stuck f] at h
      rw [h]
      exact halted ..
    rw [run,f]
    exact ih h

theorem extra {w : Bits} {c : Cmd} {n : Bound} {m : Memory} (z : Bits)
    (h : machine c n w=([],m)) :
    machine c n (w++z)=([],moreBits z m) := by
  have le := n.mono (show w.length≤(w++z).length by simp)
  unfold machine at *
  rw [← Nat.add_sub_of_le le,add]
  change run _ (run _ (under z ([c],w,[],[]))) = _
  rw [beyond z h,halted]

#print axioms extra
end SafeFind.Stacks
