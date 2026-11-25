import PhysicalPnp.FoldedSATProbeRandom
import PhysicalPnp.OraclePhysicalDiagonal
import PhysicalPnp.MachineReduction

/-! The decision-only point-query cost exceeds every polynomial in the
original bit length. The same files have a linear-time raw-tape reader. -/

namespace PhysicalPnp.FoldedSAT.Probe

open ProbeFiles (Signs)

theorem width_bound (n : ℕ) : ProbeFiles.width n ≤ 20*(n+2)^2 := by
  have digits : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  calc ProbeFiles.width n ≤ 1+(5+2*n.size)*(n+2) := ProbeFiles.width_le n
       _ ≤ 1+(5+2*n)*(n+2) := Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
       _ ≤ 20*(n+2)^2 := by nlinarith

theorem superpolynomial_queries (p : Polynomial ℕ) (start : ℕ) :
    ∃ n > start, ∀ (T : Reader) (_ : Correct n T) (s : Signs (n+1)),
      p.eval (ProbeFiles.word s false).length < T.cost (fromFile (ProbeFiles.word s false)) := by
  let size : Polynomial ℕ := 20*(Polynomial.X+2)^2
  obtain ⟨n,beyond,large⟩ := OraclePhysical.fresh_length (p.comp size) start
  have threshold : p.eval (20*(n+2)^2) < 2^n := by simpa [size,Polynomial.eval_comp] using large
  refine ⟨n,beyond,fun T ok s => ?_⟩
  have cost := decision_lower T ok s
  have small := MachineReduction.mono p ((ProbeFiles.length s false).le.trans (width_bound n))
  exact (small.trans_lt threshold).trans_le
    ((Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ n)).trans cost)

end PhysicalPnp.FoldedSAT.Probe
