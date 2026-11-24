import PhysicalPnp.PairHiddenQuantumTensorPairs

/-! A gate implementation of the global graph-basis readout. One layer of
parallel Hadamards and three layers of disjoint controlled-Z gates prepare
a message state from its ordinary computational basis label. Their adjoint
recovers the logical label, followed by ordinary single-qubit readings. -/

namespace PhysicalPnp.PairHiddenQuantumCircuit

open CubicEncoding (sign)
open PairHiddenQuantumBlock (Word cycle amp)

def edges : Fin 3 → List (Fin 5×Fin 5) :=
  ![[(0,1),(2,3)], [(1,2),(3,4)], [(4,0)]]

theorem disjoint_layers : ∀ layer, ((edges layer).flatMap (fun (i,j) => [i,j])).Nodup := by decide

def phase (x : Word) : ℤ :=
  ∏ layer : Fin 3, ((edges layer).map (fun (i,j) => sign (x i && x j))).prod

theorem ring_phase : ∀ x : Word, phase x=sign (cycle x) := by decide +kernel

def hsign (m x : Bool) := sign (m && x)

private theorem walsh : ∀ m x : Word, (∏ i, hsign (m i) (x i)) = ClauseWalsh.character (PairHiddenQuantumBlock.mask m) x := by
  set_option maxRecDepth 16384 in
  set_option maxHeartbeats 3500000 in
  decide +kernel

noncomputable def hadamard (m x : Bool) : ℂ := (hsign m x : ℂ) / (Real.sqrt 2 : ℂ)

private theorem normalization : ((Real.sqrt 2 : ℝ) : ℂ)^5=(Real.sqrt 32 : ℂ) := by
  rw [← Complex.ofReal_pow]
  apply congrArg Complex.ofReal
  symm
  apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).mpr
  rw [←pow_mul,Nat.mul_comm 5 2,pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  norm_num

noncomputable def encodeBlock (m x : Word) : ℂ :=
  (phase x : ℂ) * ∏ i, hadamard (m i) (x i)

theorem encoded_block (m x : Word) : encodeBlock m x=PairHiddenQuantumBlock.ket m x := by
  simp only [encodeBlock,hadamard,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,normalization,← Int.cast_prod,walsh,ring_phase,PairHiddenQuantumBlock.ket,
    amp,Int.cast_mul,mul_div_assoc]

noncomputable def encode (m x : PairHiddenQuantumTensor.Word b) := ∏ i, encodeBlock (m i) (x i)

theorem encoded (m x : PairHiddenQuantumTensor.Word b) : encode m x=PairHiddenQuantumTensor.ket m x := by
  simp [encode,encoded_block,PairHiddenQuantumTensor.ket]

/-- Matrix entries of the reverse circuit are the conjugate transpose of
the forward preparation entries. The result is a computational-basis ket. -/
noncomputable def decode (ψ : PairHiddenQuantumTensor.Word b → ℂ) (m : PairHiddenQuantumTensor.Word b) :=
  ∑ x, starRingEnd ℂ (encode m x)*ψ x

theorem reads (prepared observed : PairHiddenQuantumTensor.Word b) :
    decode (PairHiddenQuantumTensor.ket prepared) observed = if observed=prepared then 1 else 0 := by
  simpa only [decode,encoded] using PairHiddenQuantumTensor.ket_overlap observed prepared

def gateCount (b : ℕ) := b*(5+((List.finRange 3).map fun layer => (edges layer).length).sum)

theorem gates (b : ℕ) : gateCount b=10*b := by
  change b*10=10*b
  exact Nat.mul_comm ..

theorem hundred : gateCount 20=200 := by decide

end PhysicalPnp.PairHiddenQuantumCircuit
