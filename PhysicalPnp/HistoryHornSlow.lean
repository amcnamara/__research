import PhysicalPnp.HistoryHornLeaves
import PhysicalPnp.HistoryWriterHornReduction
import PhysicalPnp.OraclePhysicalDiagonal

/-! Exact failure of the signed-literal Horn branching strategy on the
sparse promise. A fixed one-step rejecting verifier, with unused witness
bits, has a native polynomial-time writer for this family. -/
namespace PhysicalPnp.HistoryWriter.Horn

open Reduction

def reject : Machine := ⟨0,0,fun _ s => ⟨.stay,.halt false,s⟩⟩

private theorem rejects (x witness : Word) : (reject.run (reject.initial x witness) 1).control = .halt false := rfl

noncomputable def delay (k : ℕ) : Polynomial ℕ := (2*Polynomial.X)^k

noncomputable def control (k : ℕ) := output reject Polynomial.X (1+delay k)

theorem control_writes (k : ℕ) : MachineReduction.Writes (control k) := writes ..

theorem control_result (x : Word) (k : ℕ) :
    x.length < (control k x).length ∧ Promise k (control k x) ∧
    HistoryCNF.binarySATLanguage (control k x) = false ∧ 6^x.length ≤ (read (control k x)).2 := by
  let n := x.length
  let v := (1+delay k).eval n
  let d := 2*(v+n+n+1)+1
  let z := 2*v+n+n+3
  have clk : v = 1+(2*n)^k := by simp [v,delay]
  have eq : control k x = Logical.file reject.device (HistoryCNF.siteIndex reject) x n d z := by
    simp [control,output,n,d,z,v]
  have size := depth_lt_file_length reject.device (HistoryCNF.siteIndex reject) x n d z
  have shape := profile reject.device (HistoryCNF.siteIndex reject) x n d z
  have total (w : Word) (_ : w.length ≤ Polynomial.X.eval x.length) :
      ∃ b, (reject.run (reject.initial x w) ((1 : Polynomial ℕ).eval x.length)).control = .halt b :=
    ⟨false,by simpa using rejects x w⟩
  have no : HistoryCNF.binarySATLanguage (control k x) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨word,_,halt⟩ := (extra_correct reject Polynomial.X 1 (delay k) x total).mp yes
    simp [rejects] at halt
  refine ⟨eq ▸ (lt_trans (by dsimp [d]; omega : n<d) size),?_,no,?_⟩
  · rw [eq]
    refine ⟨_,Logical.parse ..,shape.2.1,?_⟩
    rw [shape.1]
    exact le_trans (by dsimp [d]; omega : (2*n)^k ≤ d) shape.2.2
  · rw [eq] at no ⊢
    exact rejecting_scans reject.device (HistoryCNF.siteIndex reject) x n d z no

private theorem file_bound (k : ℕ) : ∃ size : Polynomial ℕ, ∀ x : Word, (control k x).length ≤ size.eval x.length := by
  obtain ⟨E,out,p,blank,writesAt⟩ := control_writes k
  refine ⟨Polynomial.X+p,fun x => ?_⟩
  obtain ⟨time,short,_,_,clean⟩ := writesAt x
  have bound := MachineReduction.output_length E out blank x _ time clean
  simp only [Polynomial.eval_add,Polynomial.eval_X]
  omega

/-- Every fixed polynomial in the actual raw file length is exceeded
by this specified reader on arbitrarily long genuine promised files.
All of these control inputs have an immediate rejecting source. -/
theorem exceeds_every_clock (k : ℕ) (clock : Polynomial ℕ) (threshold : ℕ) :
    ∃ y : Word, threshold < y.length ∧ Promise k y ∧ HistoryCNF.binarySATLanguage y = false ∧
      clock.eval y.length < (read y).2 := by
  obtain ⟨size,bound⟩ := file_bound k
  obtain ⟨n,large,escape⟩ := OraclePhysical.fresh_length (clock.comp size) threshold
  let x := List.replicate n false
  have len : x.length = n := by simp [x]
  have spec := control_result x k
  have below := MachineReduction.mono clock (bound x)
  rw [Polynomial.eval_comp] at escape
  rw [len] at below spec
  refine ⟨control k x,large.trans spec.1,spec.2.1,spec.2.2.1,?_⟩
  exact (below.trans_lt escape).trans_le ((Nat.pow_le_pow_left (by decide : 2≤6) n).trans spec.2.2.2)

end PhysicalPnp.HistoryWriter.Horn
