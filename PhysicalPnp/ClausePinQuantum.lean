import PhysicalPnp.ClausePinMemory
import PhysicalPnp.QuantumReadout

/-! Exact reads of all clamp queries force orthogonal quantum preparations.
The measurement, fixed ancilla and isometry may be chosen after the query.
Only the Hilbert space carrying the preparation enters the dimension bound. -/

namespace PhysicalPnp.ClausePinQuantum

open scoped InnerProductSpace
open ClauseTriplePins (Position Program reply)
open QuantumReadout (yesProbability)

noncomputable section

variable {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]

structure Reader (n k : ℕ) (E A : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] where
  prepare : Program n k→E
  normalized : ∀P,‖prepare P‖=1
  process : Position n k→E→ₗᵢ[ℂ] A
  yesSpace : Position n k→Submodule ℂ A

def probability (r : Reader n k E A) (P : Program n k) (s : Position n k) :=
  yesProbability (r.yesSpace s) (r.process s (r.prepare P))

def Accurate (r : Reader n k E A) (ε : ℝ) :=
  ∀ P s,|probability r P s-(if reply P s then (1:ℝ) else 0)|≤ε

theorem overlap (r : Reader n k E A) (ε : ℝ) (small : ε≤1/2) (ok : Accurate r ε)
    (P Q : Program n k) (different : P≠Q) :
    ‖⟪r.prepare P,r.prepare Q⟫_ℂ‖^2+(1-2*ε)^2≤1 := by
  have distinguish : reply P≠reply Q := fun e=>different (ClausePinMemory.reply_injective n k e)
  obtain ⟨s,diff⟩ := Function.ne_iff.mp distinguish
  have physical := QuantumReadout.projective_bias_bound (r.yesSpace s)
    (x:=r.process s (r.prepare P)) (y:=r.process s (r.prepare Q))
    (by simp [r.normalized]) (by simp [r.normalized])
  rw [(r.process s).inner_map_map] at physical
  change _+(probability r Q s-probability r P s)^2≤1 at physical
  obtain ⟨pl,pr⟩ := abs_le.mp (ok P s)
  obtain ⟨ql,qr⟩ := abs_le.mp (ok Q s)
  have apart : 1-2*ε≤|probability r Q s-probability r P s| := by
    cases p : reply P s <;> cases q : reply Q s
    · exact (diff (p.trans q.symm)).elim
    · simp only [p,q,Bool.false_eq_true,if_false,if_true] at pl pr ql qr
      exact le_abs.mpr (.inl (by linarith))
    · simp only [p,q,Bool.false_eq_true,if_false,if_true] at pl pr ql qr
      exact le_abs.mpr (.inr (by linarith))
    · exact (diff (p.trans q.symm)).elim
  have limit := pow_le_pow_left₀ (by linarith : 0≤1-2*ε) apart 2
  rw [sq_abs] at limit
  linarith

theorem orthonormal (r : Reader n k E A) (ok : Accurate r 0) :
    Orthonormal ℂ r.prepare := by
  refine ⟨r.normalized,?_⟩
  intro P Q diff
  have h := overlap r 0 (by norm_num) ok P Q diff
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (⟪r.prepare P,r.prepare Q⟫_ℂ)]

theorem dimension [FiniteDimensional ℂ E] (r : Reader n k E A) (ok : Accurate r 0) :
    2^(n.choose k)≤Module.finrank ℂ E := by
  simpa only [Program,Fintype.card_fun,Fintype.card_bool,ClauseTriplePins.position_count] using
    (orthonormal r ok).linearIndependent.fintype_card_le_finrank

theorem qubits (r : Reader n k (QuantumReadout.Register b) A) (ok : Accurate r 0) : n.choose k≤b := by
  have h := dimension r ok
  rw [show Module.finrank ℂ (QuantumReadout.Register b)=2^b by
    simp [QuantumReadout.Register,Fintype.card_fun]] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h

end
end PhysicalPnp.ClausePinQuantum
