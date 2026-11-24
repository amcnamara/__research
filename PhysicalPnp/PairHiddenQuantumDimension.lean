import PhysicalPnp.QuantumReadout

/-! A global exact reader needs Hilbert dimension at least the number of
messages. The two-site privacy condition adds no hypothesis to this
lower bound. One can use a fixed ancilla and an isometry before readout. -/

namespace PhysicalPnp.PairHiddenQuantumDimension

open scoped InnerProductSpace
open QuantumReadout (yesProbability Register)

noncomputable section

variable {I E A : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]

theorem dimension (states : I→E) (unit : ∀i,‖states i‖=1) (U : E→ₗᵢ[ℂ] A)
    (test : I→Submodule ℂ A)
    (exact_read : ∀i j,yesProbability (test i) (U (states j))=if j=i then 1 else 0) :
    Fintype.card I≤Module.finrank ℂ E := by
  have basis : Orthonormal ℂ states := by
    refine ⟨unit,?_⟩
    intro i j distinct
    have bound := QuantumReadout.projective_bias_bound (test i) (x:=U (states i)) (y:=U (states j))
      (by simp [unit]) (by simp [unit])
    rw [U.inner_map_map,exact_read,exact_read,if_neg (Ne.symm distinct),if_pos rfl] at bound
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (⟪states i,states j⟫_ℂ)]
  exact basis.linearIndependent.fintype_card_le_finrank

theorem bits (n q : ℕ) (states : (Fin n→Bool)→Register q) (unit : ∀i,‖states i‖=1)
    (U : Register q→ₗᵢ[ℂ] A) (test : (Fin n→Bool)→Submodule ℂ A)
    (exact_read : ∀i j,yesProbability (test i) (U (states j))=if j=i then 1 else 0) : n≤q := by
  have h := dimension states unit U test exact_read
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  simpa [Register,Fintype.card_fun] using h

end
end PhysicalPnp.PairHiddenQuantumDimension
