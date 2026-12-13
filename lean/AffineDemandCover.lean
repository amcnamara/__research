import Mathlib.Tactic

/-! Anonymous record forms in a bucket on three apparent variable pairs.
The six formal entries are x, y, z, xy, xz, yz. Only the separating
valuation uses actual products. The sum of seven records holds everywhere. -/
namespace AffineDemand

abbrev Corner := Fin 8
abbrev Point := Fin 64

def low (d : Corner) (p : Point) : Bool :=
  let a := p.val.testBit 0
  let b := p.val.testBit 1
  let c := p.val.testBit 2
  let ab := p.val.testBit 3
  let ac := p.val.testBit 4
  let bc := p.val.testBit 5
  match d.val with
  | 0 => true ^^ a ^^ b ^^ c ^^ ab ^^ ac ^^ bc
  | 1 => c ^^ ac ^^ bc
  | 2 => b ^^ ab ^^ bc
  | 3 => bc
  | 4 => a ^^ ab ^^ ac
  | 5 => ac
  | 6 => ab
  | _ => false

def row (d r : Corner) (p : Point) : Bool := low d p ^^ low r p

def atCorner (c : Corner) : Point :=
  match c.val with
  | 0 => 0
  | 1 => 4
  | 2 => 2
  | 3 => 38
  | 4 => 1
  | 5 => 21
  | 6 => 11
  | _ => 63

def total (p : Point) : List (Corner × Corner) → Bool
  | [] => false
  | (d,r) :: ts => row d r p ^^ total p ts

def block (d : Corner) : List (Corner × Corner) :=
  (([0,1,2,3,4,5,6,7] : List Corner).filter (· != d)).map (d, ·)

set_option maxHeartbeats 4000000 in
theorem pointLaw : ∀ d r c : Corner,
    row d r (atCorner c) = (decide (c=d) ^^ decide (c=r)) := by decide

set_option maxHeartbeats 4000000 in
theorem blockLaw : ∀ (d : Corner) (p : Point), total p (block d) = true := by decide

theorem unavailable (c : Corner) (ts : List (Corner × Corner))
    (h : ∀ t ∈ ts, t.1 ≠ c ∧ t.2 ≠ c) : total (atCorner c) ts = false := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨d,r⟩
    have hm : d ≠ c ∧ r ≠ c := h (d,r) (by simp)
    have ht : ∀ t ∈ ts, t.1 ≠ c ∧ t.2 ≠ c := by
      intro t mem
      exact h t (List.mem_cons_of_mem _ mem)
    rw [total,pointLaw,ih ht]
    simp [Ne.symm hm.1, Ne.symm hm.2]

/-- Rows may be mixed across all missing corners in D, with arbitrary repetitions.
The tester cannot use a record reporting the assignment under test. -/
theorem cover (D : Corner → Prop) (c : Corner) :
    (∃ ts : List (Corner × Corner),
      (∀ t ∈ ts, D t.1 ∧ t.2 ≠ t.1 ∧ t.2 ≠ c) ∧
      ∀ p, total p ts = true) ↔ D c := by
  constructor
  · rintro ⟨ts,h,hs⟩
    by_contra miss
    have hn := unavailable c ts (by
      intro t mem
      obtain ⟨d,_,ne⟩ := h t mem
      exact ⟨fun e => miss (e ▸ d),ne⟩)
    rw [hs] at hn
    contradiction
  · intro hc
    refine ⟨block c, ?_, blockLaw c⟩
    intro t mem
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
    have hr' : r ≠ c := by simpa using (List.mem_filter.mp hr).2
    exact ⟨hc,hr',hr'⟩

#print axioms pointLaw
#print axioms blockLaw
#print axioms cover

end AffineDemand
