import PhysicalPnp.GroundReadoutGateError

/-! Exact tradeoff between false rejections and false acceptances for
gate simulation by a finite public mixture of binary physical gadgets. -/

namespace PhysicalPnp.GroundReadoutGateError

open GroundReadoutGate (Triple Predicate gate)
open GroundReadoutGadgets (Physical)

def Admissible (sign : Bool) (reject accept : ℚ) : Prop :=
  ∃ (n : ℕ) (mass : Fin n→ℚ) (table : Fin n→Predicate),
    (∀ i, 0≤mass i) ∧ (∑ i,mass i)=1 ∧ (∀ i, Physical (table i)) ∧
    ∀ x, error mass table sign x ≤ if gate sign x then reject else accept

private theorem labels : ∀ sign j, gate sign (critical sign j)=decide (j≠3) := by decide

private theorem has_row : ∀ (s : Bool) (i j : Fin 4),
    miss (change s i) s (critical s j) = if i=j then 1 else 0 := by decide

theorem critical_error (mass : Fin 4→ℚ) (s : Bool) (j : Fin 4) :
    error mass (change s) s (critical s j)=mass j := by
  simp [error,has_row]

private theorem off_rows (mass : Fin 4→ℚ) (s : Bool) (x : Triple) (outside : ∀ j, x≠critical s j) :
    error mass (change s) s x=0 := by
  simp [error,miss,change,outside]

def trade (accept : ℚ) (j : Fin 4) := if j=3 then accept else (1-accept)/3

theorem tradeoff (sign : Bool) (α β : ℚ) (a : 0≤α) (b : 0≤β) (top : β≤1) :
    Admissible sign α β ↔ 1 ≤ 3*α+β := by
  have z : (0 : Fin 4)≠3 := by decide
  have o : (1 : Fin 4)≠3 := by decide
  have t : (2 : Fin 4)≠3 := by decide
  constructor
  · rintro ⟨_,mass,table,norm,unit,ok,limits⟩
    have sum := critical_sum mass norm unit table ok sign
    have bound (j : Fin 4) := limits (critical sign j)
    simp only [labels] at bound
    rw [Fin.sum_univ_four] at sum
    have h0 := bound 0
    have h1 := bound 1
    have h2 := bound 2
    have h3 := bound 3
    simp [z,o,t] at h0 h1 h2 h3
    linarith only [sum,h0,h1,h2,h3]
  · intro side
    have mass (i : Fin 4) : 0≤trade β i := by
      unfold trade
      split
      · exact b
      · linarith only [top]
    have unit : ∑ i,trade β i=1 := by
      rw [Fin.sum_univ_four]
      simp [trade,z,o,t]
      ring
    refine ⟨4,trade β,change sign,mass,unit,gadgets sign,?_⟩
    intro x
    by_cases present : ∃j, x=critical sign j
    · obtain ⟨j,rfl⟩ := present
      rw [critical_error,labels]
      by_cases eq : j=3
      · simp [trade,eq]
      · simp [trade,eq]
        linarith only [side]
    · rw [off_rows (trade β) sign x (not_exists.mp present)]
      cases gate sign x <;> assumption

end PhysicalPnp.GroundReadoutGateError
