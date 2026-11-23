import PhysicalPnp.ClauseSpectralSearch
import PhysicalPnp.ClauseViolationMomentsCost
import PhysicalPnp.SpectralUnitUpper

/-! Count the actual ordered clause tuples evaluated by the tabulated
implementation. The number is independent of pin values, and includes every
conditional score along the chosen assignment. -/

namespace PhysicalPnp.ClauseSpectralWork

open LocalReferenceSpin (Formula)
open ClauseViolationMoments (Pins)
open RationalNegativeDirection (Vec quad)
open ClauseSpectralSearch (witness discover score)
open WeightedAssignmentSearch (walk choose decode)

def leaves (m d : ℕ) := ∑ k : Fin (2*d+2), m^k.val

def table (F : Formula n) (d : ℕ) (pins : Pins n) : (ℕ → ℚ) × ℕ :=
  let reports := Vector.ofFn fun k : Fin (2*d+2) => ClauseViolationMoments.run F k.val pins
  (fun k => if h : k<2*d+2 then ((reports[k]).value:ℚ) else 0,
    ∑ k : Fin (2*d+2), (reports[k]).visits)

theorem table_eq (F : Formula n) (d : ℕ) (pins : Pins n) :
    table F d pins = (ClauseSpectralSearch.cached d (ClauseSpectralSearch.raw F pins),leaves F.length d) := by
  apply Prod.ext
  · funext k
    by_cases h : k<2*d+2 <;> simp [table,ClauseSpectralSearch.cached,h,ClauseSpectralSearch.raw,ClauseViolationMoments.moment]
  · simp [table,ClauseViolationMoments.tuple_visits,leaves]

def reconstruct (F : Formula n) (d : ℕ) (c : Vec (d+1)) : List (Fin n) → Pins n → Pins n × ℕ
  | [],pins => (pins,0)
  | i::rest,pins =>
    let child := table F d ((i,false)::pins)
    let pick := decide (-quad (FilteredEnergyTrace.matrix d child.1) c ≤ 0)
    let next := reconstruct F d c rest ((i,pick)::pins)
    (next.1,child.2+next.2)

theorem reconstruct_eq (F : Formula n) (d : ℕ) (c : Vec (d+1)) (todo : List (Fin n)) (pins : Pins n) :
    reconstruct F d c todo pins = (walk (score F d c) todo pins, todo.length*leaves F.length d) := by
  induction todo generalizing pins with
  | nil => simp [reconstruct,walk]
  | cons i rest ih => simp [reconstruct,table_eq,ih,walk,choose,score,Nat.succ_mul,Nat.add_comm]

def measured (F : Formula n) (d : ℕ) : Option (Fin n → Bool) × ℕ :=
  let root := table F d []
  match FilteredEnergyTrace.filter d root.1 with
  | none => (none,root.2)
  | some c =>
    let result := reconstruct F d c (List.finRange n) []
    (some (decode result.1),root.2+result.2)

theorem measured_eq (F : Formula n) (d : ℕ) :
    measured F d = (witness F d, (if (witness F d).isSome then n+1 else 1)*leaves F.length d) := by
  have same : FilteredEnergyTrace.filter d (ClauseSpectralSearch.cached d (ClauseSpectralSearch.raw F []))=discover F d := rfl
  simp only [measured,table_eq,witness,same,reconstruct_eq]
  rcases Option.eq_none_or_eq_some (discover F d) with no|⟨c,yes⟩
  · simp [no]
  · simp [yes,WeightedAssignmentSearch.assignment,Nat.succ_mul,Nat.add_comm]

theorem highest_order (m d : ℕ) : m^(2*d+1) ≤ leaves m d := by
  exact Finset.single_le_sum (s:=Finset.univ) (f:=fun i : Fin (2*d+2) => m^i.val)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨2*d+1,by omega⟩ : Fin (2*d+2)))

theorem units (n d : ℕ) : (∃ x, witness (SpectralUnitLower.units n) d=some x) ↔ n/2≤d :=
  (ClauseSpectralSearch.recognizes _ _).trans (SpectralUnitUpper.degree_budget n d)

/-- On the 100 positive units, processing just the highest unpinned moment
at the first successful level visits 10^202 ordered clause tuples. -/
theorem hundred : (∃ x,witness (SpectralUnitLower.units 100) 50=some x) ∧
    (∀ d<50, witness (SpectralUnitLower.units 100) d=none) ∧
    (ClauseViolationMoments.run (SpectralUnitLower.units 100) 101 []).visits=10^202 := by
  refine ⟨(units 100 50).mpr (by decide),?_,?_⟩
  · intro d below
    cases h : witness (SpectralUnitLower.units 100) d with
    | none => rfl
    | some x =>
      have enough := (units 100 d).mp ⟨x,h⟩
      omega
  · rw [ClauseViolationMoments.tuple_visits]
    simp only [SpectralUnitLower.units,List.length_ofFn]
    change ((10:ℕ)^2)^101=10^202
    rw [←pow_mul]

end PhysicalPnp.ClauseSpectralWork
