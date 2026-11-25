import PhysicalPnp.FoldedSATAffine
import PhysicalPnp.FoldedSATMeshFileFamily
import PhysicalPnp.MachineReduction
import PhysicalPnp.IsingLocalHierarchy

/-! Explicit raw tautology files with many exact affine pieces. At length
`L` the bound already dominates `2^((L-1)/(8+4*L.size))`. Each available
affine formula may be selected by an arbitrary rule depending on the input
point. The statement concerns the unfolded representation of this field. -/
namespace PhysicalPnp.FoldedSAT.MeshFiles

open RobustRibbon (Interval)
open private pow_dominates from PhysicalPnp.IsingLocalHierarchy

abbrev Covers (n : ℕ) (a b : Fin m→ℝ) : Prop :=
  ∀x : Interval,∃j,signal (RobustWitness.load (file n)).source x.val=a j*x.val+b j

theorem pieces (n : ℕ) (a b : Fin m→ℝ) (covered : Covers n a b) : 2^n≤m := by
  rw [←models n];exact Affine.model_count _ a b covered

theorem pieces_in_bits (n : ℕ) (a b : Fin m→ℝ) (covered : Covers n a b) :
    let L:=(file n).length
    2^((L-1)/(8+4*L.size))≤m := by
  let L:=(file n).length
  have fits : n≤L:=by dsimp [L];rw [bits];omega
  have monotone:=Nat.mul_le_mul_left (4*n) (Nat.size_le_size fits)
  have h : L-1≤n*(8+4*L.size) := by
    have l : L≤1+8*n+4*n*n.size:=file_length n
    nlinarith [Nat.sub_add_cancel (show 1≤L by dsimp [L];rw [bits];omega)]
  have quotient : (L-1)/(8+4*L.size)≤(n*(8+4*L.size))/(8+4*L.size) := Nat.div_le_div_right h
  have small : (L-1)/(8+4*L.size)≤n:=by simpa [Nat.mul_div_cancel _ (by omega : 0<8+4*L.size)] using quotient
  exact (Nat.pow_le_pow_right (by decide) small).trans (pieces n a b covered)

private theorem monomial_bound (p : Polynomial ℕ) : ∃C d : ℕ,∀n : ℕ,1≤n→p.eval n≤C*n^d := by
  induction p using Polynomial.induction_on' with
  | monomial k c=>exact ⟨c,k,fun n _=>by simp⟩
  | add p q ih jh=>
    obtain ⟨C,d,left⟩:=ih
    obtain ⟨B,e,right⟩:=jh
    refine ⟨C+B,max d e,fun n hn=>?_⟩
    rw [Polynomial.eval_add,Nat.add_mul]
    exact Nat.add_le_add ((left n hn).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_right hn (le_max_left ..))))
      ((right n hn).trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_right hn (le_max_right ..))))

/-- Every fixed polynomial in the original binary length is exceeded on
every sufficiently large member, even permitting a separate exact affine
table and a separate selector for each file. -/
theorem eventual (p : Polynomial ℕ) : ∃N : ℕ,∀n≥N,∀ {m : ℕ} (a b : Fin m→ℝ),Covers n a b→p.eval (file n).length<m := by
  let size : Polynomial ℕ:=1+8*Polynomial.X+4*Polynomial.X^2
  obtain ⟨C,d,bound⟩:=monomial_bound (p.comp size)
  obtain ⟨N,large⟩:=Filter.eventually_atTop.mp (pow_dominates C d)
  refine ⟨N+1,fun n hn m a b covered=>?_⟩
  have h : p.eval (1+8*n+4*n^2)≤C*n^d:=by simpa [size,Polynomial.eval_comp] using bound n (by omega)
  exact (((MachineReduction.mono p (polynomial_length n)).trans h).trans_lt (large n (by omega))).trans_le (pieces n a b covered)

theorem no_polynomial (p : Polynomial ℕ) (start : ℕ) :
    ∃ n>start,start<(file n).length ∧ HistoryCNF.BinarySAT (file n) ∧
      ∀ {m : ℕ} (a b : Fin m→ℝ),Covers n a b→p.eval (file n).length<m := by
  obtain ⟨N,large⟩:=eventual p
  let n:=max start N+1
  have bigger : start<n:=(le_max_left ..).trans_lt (Nat.lt_succ_self _)
  refine ⟨n,bigger,?_,sat n,large n ((le_max_right ..).trans (Nat.le_succ _))⟩
  rw [bits];omega

end PhysicalPnp.FoldedSAT.MeshFiles
