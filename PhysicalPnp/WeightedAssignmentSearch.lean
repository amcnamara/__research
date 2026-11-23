import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! Turn a positive unnormalized score into an explicit assignment. A trace
implementation supplies the two child scores from public data. The search
follows one positive child per variable and records every chosen value. -/

namespace PhysicalPnp.WeightedAssignmentSearch

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Pins (n : ℕ) := List (Fin n × Bool)

def Extends (pins : Pins n) (x : Bits n) := ∀ p ∈ pins, x p.1 = p.2

instance (pins : Pins n) (x : Bits n) : Decidable (Extends pins x) := by
  unfold Extends
  infer_instance

def trace (weight : Bits n → ℚ) (pins : Pins n) : ℚ :=
  ∑ x : Bits n, if Extends pins x then weight x else 0

theorem additive (weight : Bits n → ℚ) (pins : Pins n) (i : Fin n) :
    trace weight pins = trace weight ((i,false)::pins) + trace weight ((i,true)::pins) := by
  unfold trace
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have cons (b : Bool) : Extends ((i,b)::pins) x ↔ x i=b ∧ Extends pins x := by
    simp [Extends]
  cases value : x i <;> by_cases ok : Extends pins x <;> simp [cons, value, ok]

def choose (score : Pins n → ℚ) (pins : Pins n) (i : Fin n) : Bool :=
  decide (score ((i,false)::pins) ≤ 0)

def walk (score : Pins n → ℚ) : List (Fin n) → Pins n → Pins n
  | [], pins => pins
  | i::rest, pins => walk score rest ((i,choose score pins i)::pins)

theorem keeps (score : Pins n → ℚ) (todo : List (Fin n)) (pins : Pins n) :
    pins ⊆ walk score todo pins := by
  induction todo generalizing pins with
  | nil => exact fun _ h => h
  | cons i rest ih => exact fun _ h => ih _ (List.mem_cons_of_mem _ h)

theorem covers (score : Pins n → ℚ) (todo : List (Fin n)) (pins : Pins n)
    (i : Fin n) (hi : i∈todo) : ∃ v, (i,v) ∈ walk score todo pins := by
  induction todo generalizing pins with
  | nil => contradiction
  | cons j rest ih =>
    rcases List.mem_cons.mp hi with rfl|later
    · exact ⟨_,keeps score rest _ List.mem_cons_self⟩
    · exact ih _ later

theorem positive (score : Pins n → ℚ)
    (splitScore : ∀ pins i, score pins = score ((i,false)::pins) + score ((i,true)::pins))
    (todo : List (Fin n)) (pins : Pins n) (good : 0 < score pins) :
    0 < score (walk score todo pins) := by
  induction todo generalizing pins with
  | nil => exact good
  | cons i rest ih =>
    apply ih
    by_cases yes : score ((i,false)::pins)≤0
    · simp only [choose,decide_eq_true yes]
      linarith only [splitScore pins i,good,yes]
    · simpa [choose,yes] using lt_of_not_ge yes

def decode : Pins n → Bits n
  | [] => fun _ => false
  | p::rest => Function.update (decode rest) p.1 p.2

theorem decode_eq (pins : Pins n) (x : Bits n) (ok : Extends pins x) (i : Fin n)
    (hit : ∃ v, (i,v)∈pins) : decode pins i=x i := by
  induction pins with
  | nil => simp at hit
  | cons p rest ih =>
    by_cases same : i=p.1
    · subst i
      simpa [decode] using (ok p List.mem_cons_self).symm
    · rw [decode,Function.update_of_ne same]
      apply ih (fun q h => ok q (List.mem_cons_of_mem _ h))
      obtain ⟨v,h⟩ := hit
      rcases List.mem_cons.mp h with eq|tail
      · exact (same (congrArg Prod.fst eq)).elim
      · exact ⟨v,tail⟩

def assignment (score : Pins n → ℚ) : Bits n :=
  decode (walk score (List.finRange n) [])

theorem succeeds (weight : Bits n → ℚ) (score : Pins n → ℚ)
    (computes : ∀ pins, score pins=trace weight pins) (good : 0<score []) :
    0 < weight (assignment score) := by
  classical
  let pins := walk score (List.finRange n) []
  have add (ps : Pins n) (i : Fin n) := additive weight ps i
  have found : 0 < trace weight pins := by
    rw [← computes]
    exact positive score (by intros; simpa only [computes] using add _ _) _ _ good
  have witness : ∃ x, Extends pins x ∧ 0 < weight x := by
    by_contra! none
    have bound : trace weight pins ≤ 0 := Finset.sum_nonpos fun x _ => by
      by_cases here : Extends pins x
      · simpa only [if_pos here] using none x here
      · simp [here]
    exact (not_lt_of_ge bound) found
  obtain ⟨x,ok,positiveWeight⟩ := witness
  have equality : assignment score=x := funext fun i =>
    decode_eq pins x ok i (covers score (List.finRange n) [] i (by simp))
  simpa only [equality] using positiveWeight

/-- The root score is supplied by the caller. Reconstruction asks only for
the false child at each variable. The other score follows from additivity. -/
def counted (score : Pins n → ℚ) : List (Fin n) → Pins n → Pins n × ℕ
  | [], pins => (pins,0)
  | i::rest, pins =>
    let tail := counted score rest ((i, choose score pins i)::pins)
    (tail.1,tail.2+1)

theorem counted_run (score : Pins n → ℚ) (todo : List (Fin n)) (pins : Pins n) :
    counted score todo pins = (walk score todo pins,todo.length) := by
  induction todo generalizing pins with
  | nil => rfl
  | cons i rest ih => simp [counted,walk,ih]

theorem query_count (score : Pins n → ℚ) : (counted score (List.finRange n) []).2 = n := by
  simp [counted_run]

end PhysicalPnp.WeightedAssignmentSearch
