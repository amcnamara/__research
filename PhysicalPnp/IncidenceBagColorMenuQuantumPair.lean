import PhysicalPnp.IncidenceBagColorMenuQubit

/-! Two hidden signs and one late coordinate. A single qubit with rational
density entries beats a single classical bit on this bounded-error task.
The two readouts are the ordinary basis and its Hadamard rotation. -/
namespace PhysicalPnp.IncidenceBag.Color.SAT.Menu.Quantum.Pair
open Matrix
open scoped Matrix ComplexOrder
open QuantumSearchMixedAdvice (Density)
open private hadamardMatrix scale scale_star scale_mul from PhysicalPnp.QuantumSearchDecisionBitsBorn
noncomputable section

def amplitude (s : Bits 2) (i : Bool) : ℂ :=
  (if i=s 0 then 2 else 1) * (if i && s 1 then -1 else 1)

def body (s : Bits 2) : Op Bool := fun i j=>amplitude s i*amplitude s j/5

private theorem real_amplitude (s : Bits 2) (i : Bool) : star (amplitude s i)=amplitude s i := by
  unfold amplitude
  split <;> split <;> norm_num

def state (s : Bits 2) : Density Bool where
  op:=body s
  positive:=by
    let K : Matrix Bool (Fin 5) ℂ := fun i _=>amplitude s i/5
    have form : K*Kᴴ=body s := by
      ext i j
      simp [K,Matrix.mul_apply,Matrix.conjTranspose_apply,body,←starRingEnd_apply,real_amplitude]
      rw [starRingEnd_apply,real_amplitude]
      rw [map_ofNat]
      ring
    exact form ▸ Matrix.posSemidef_self_mul_conjTranspose K
  trace_one:=by
    cases x:s 0 <;> cases y:s 1 <;> norm_num [body,amplitude,Matrix.trace,Fintype.sum_bool,x,y]

private theorem rotated (o i j : Bool) : (complementary o).val i j =
    (if o && (i != j) then -(1/2) else 1/2 : ℂ) := by
  cases o <;> cases i <;> cases j <;>
    norm_num [complementary,QuantumSearchDecisionBits.hadamard,hadamardMatrix,projector,
      Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_bool,scale_star,scale_mul]

theorem measured (s : Bits 2) :
    born (state s) (projector (s 0))=4/5 ∧ born (state s) (complementary (s 1))=9/10 := by
  change ((body s*(projector (s 0)).val).trace.re=_) ∧ ((body s*(complementary (s 1)).val).trace.re=_)
  cases x:s 0 <;> cases y:s 1 <;>
    norm_num [Matrix.trace,Matrix.mul_apply,Fintype.sum_bool,rotated,body,amplitude,projector,
      Matrix.diagonal_apply,x,y]

def score (write : Bits 2 → Bool) (read : Bool → Fin 2 → Bool) : ℕ :=
  (Finset.univ.filter (fun v : Bits 2 × Fin 2 => read (write v.1) v.2=v.1 v.2)).card

/-- All 16 encoders and all 16 decoding tables. Inputs and queries are
uniform and independent. The bound also holds after averaging seeds. -/
theorem one_bit : ∀ write : Bits 2→Bool,∀ read : Bool→Fin 2→Bool,score write read≤6 := by decide

theorem classical_attains : score (fun s=>s 0) (fun b i=>if i=0 then b else false)=6 := by decide

theorem randomized [Fintype S] (write : S→Bits 2→Bool) (read : S→Bool→Fin 2→Bool)
    (p : S→ℝ) (positive : ∀i,0≤p i) (unit : ∑i,p i=1) :
    (∑i,p i*((score (write i) (read i):ℝ)/8))≤3/4 := by
  calc
    _≤∑i,p i*(3/4) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (positive i)
      have h : (score (write i) (read i) : ℝ)≤6 := by exact_mod_cast one_bit (write i) (read i)
      linarith
    _=_ := by rw [←Finset.sum_mul,unit,one_mul]

theorem advantage (s : Bits 2) :
    (born (state s) (projector (s 0))+born (state s) (complementary (s 1)))/2=17/20 ∧ (3/4:ℝ)<17/20 := by
  rw [(measured s).1,(measured s).2]; norm_num

end
end PhysicalPnp.IncidenceBag.Color.SAT.Menu.Quantum.Pair
