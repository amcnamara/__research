import PhysicalPnp.QuantumSearchFour

/-! The retained record may itself be an arbitrary message-dependent pure
quantum state in a d-dimensional register. Common isometric preprocessing
loads it into the address and work registers. Each final success is bounded
by the sum of the basis-input successes, by linearity and Cauchy-Schwarz. -/

namespace PhysicalPnp.QuantumSearchRegister

open QuantumSearchHybrid (State Reader run success pack)

noncomputable section
variable {A X K : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

abbrev Memory (A : Type*) := EuclideanSpace ℂ A

theorem at_sum {I J H : Type*} [Fintype I] [Fintype J] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (v : I→State J H) (j : J) : (∑i,v i) j=∑i,v i j :=
  map_sum (PiLp.projₗ (𝕜:=ℂ) 2 (fun _ : J=>H) j) v Finset.univ

def mode (a : A) : Memory A := EuclideanSpace.single a 1

theorem mode_norm (a : A) : ‖mode a‖=1 := by simp [mode]

theorem expand (z : Memory A) : (∑a,z a • mode a)=z := by
  ext j
  simp [at_sum,PiLp.smul_apply,mode,EuclideanSpace.single_apply,mul_ite]

omit [DecidableEq A] in
theorem combination {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (z : Memory A) (unit : ‖z‖=1) (v : A→H) : ‖∑a,z a • v a‖^2≤∑a,‖v a‖^2 := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a=>‖z a‖) (fun a=>‖v a‖)
  have mass : (∑a,‖z a‖^2)=1 := by rw [←PiLp.norm_sq_eq_of_L2,unit]; norm_num
  rw [mass,one_mul] at cs
  apply le_trans _ cs
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa only [norm_smul] using (norm_sum_le Finset.univ (fun a=>z a • v a))

def flipMap (i : X) : State X K →ₗ[ℂ] State X K where
  toFun := QuantumSearchHybrid.flip i
  map_add' u v := by
    ext j
    by_cases h : j=i <;> simp [QuantumSearchHybrid.flip,pack,h,PiLp.add_apply,neg_add,add_comm]
  map_smul' c u := by
    ext j
    by_cases h : j=i <;> simp [QuantumSearchHybrid.flip,pack,h,PiLp.smul_apply]

def evolve (steps : ℕ→State X K →ₗᵢ[ℂ] State X K) (i : X) : ℕ→Module.End ℂ (State X K)
  | 0 => LinearMap.id
  | t+1 => (steps t).toLinearMap.comp ((flipMap i).comp (evolve steps i t))

theorem evolves (r : Reader X K) (i : X) (t : ℕ) : evolve r.step i t r.start=run r (some i) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [evolve,flipMap,ih,run]

/-- One fixed physical routine for all messages. All message dependence
before the queries comes from the prepared memory ket. -/
structure Device (A X K : Type*) [Fintype A] [Fintype X] [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  load : Memory A→ₗᵢ[ℂ] State X K
  steps : ℕ→State X K →ₗᵢ[ℂ] State X K

def reader (d : Device A X K) (z : Memory A) (unit : ‖z‖=1) : Reader X K :=
  ⟨d.load z,(d.load.norm_map z).trans unit,d.steps⟩

def finalState (d : Device A X K) (t : ℕ) (i : X) : Memory A→ₗ[ℂ] State X K :=
  (evolve d.steps i t).comp d.load.toLinearMap

omit [DecidableEq A] in
theorem final_eq (d : Device A X K) (z : Memory A) (unit : ‖z‖=1) (t : ℕ) (i : X) :
    finalState d t i z=run (reader d z unit) (some i) t :=
  evolves (reader d z unit) i t

theorem contribution (d : Device A X K) (z : Memory A) (unit : ‖z‖=1) (t : ℕ) (i : X) :
    ‖finalState d t i z i‖^2 ≤ ∑a,‖finalState d t i (mode a) i‖^2 := by
  have eq := congrArg (fun y=>finalState d t i y i) (expand z)
  simp only [map_sum,map_smul,at_sum,PiLp.smul_apply] at eq
  rw [←eq]
  exact combination z unit _

theorem aggregate (d : Device A X K) (encoded : X→Memory A) (unit : ∀i,‖encoded i‖=1) (t : ℕ) :
    (∑i,‖finalState d t i (encoded i) i‖^2)≤(Fintype.card A:ℝ)*(2*(t:ℝ)+1)^2 := by
  calc
    _ ≤ ∑i : X,∑a : A,‖finalState d t i (mode a) i‖^2 :=
      Finset.sum_le_sum (fun i _=>contribution d (encoded i) (unit i) t i)
    _ = ∑a : A,∑i : X,‖finalState d t i (mode a) i‖^2 := Finset.sum_comm
    _ ≤ ∑_ : A,(2*(t:ℝ)+1)^2 := Finset.sum_le_sum (fun a _=>by
      simpa only [success,←final_eq d (mode a) (mode_norm a) t] using
        QuantumSearchHybrid.aggregate (reader d (mode a) (mode_norm a)) t)
    _ = _ := by simp

theorem dimension (d : Device A X K) (encoded : X→Memory A) (unit : ∀i,‖encoded i‖=1)
    (t : ℕ) (p : ℝ) (good : ∀i,p≤‖finalState d t i (encoded i) i‖^2) :
    p*(Fintype.card X:ℝ)≤(Fintype.card A:ℝ)*(2*(t:ℝ)+1)^2 := by
  calc
    _ = ∑_ : X,p := by simp [mul_comm]
    _ ≤ _ := (Finset.sum_le_sum (fun i _=>good i)).trans (aggregate d encoded unit t)


theorem hundred_1023 {a t : ℕ} (d : Device (QuantumSearchAdvice.Bits a) (QuantumSearchAdvice.Bits 100) K)
    (z : QuantumSearchAdvice.Bits 100→Memory (QuantumSearchAdvice.Bits a)) (unit : ∀i,‖z i‖=1)
    (calls : t≤1023) (good : ∀i,4/5≤‖finalState d t i (z i) i‖^2) : 78≤a := by
  have bound := dimension d z unit t (4/5) good
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] at bound
  by_contra! small
  have cap : (2:ℝ)^a≤2^77 := pow_le_pow_right₀ (by norm_num) (by omega)
  have maxCall : (2*(t:ℝ)+1)^2≤2047^2 := by
    apply pow_le_pow_left₀ (by positivity)
    have clock : (t:ℝ)≤1023 := by exact_mod_cast calls
    linarith
  have high := bound.trans (mul_le_mul cap maxCall (sq_nonneg _) (by positivity))
  norm_num at high

end
end PhysicalPnp.QuantumSearchRegister
