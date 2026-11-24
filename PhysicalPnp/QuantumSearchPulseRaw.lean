import PhysicalPnp.QuantumSearchPulseGenerator
import PhysicalPnp.QuantumSearchPulseMixed
import PhysicalPnp.QuantumSearchDecisionScale
import PhysicalPnp.QuantumSearchDecisionBits

/-! On the matched signed-unit files, the candidate projector controls a
fractional phase by the truth of the actual parsed formula. Two indexed
polarity reads decide the same serialized SAT verdict. -/
namespace PhysicalPnp.QuantumSearchPulse

open QuantumCoolingPinned (Bits)
open QuantumSearchHybrid (State)
open QuantumSearchRegister (Device Memory)
open QuantumSearchDecision (Measurement probability)
open QuantumSearchDecisionRaw (raw formula)
open private pow_dominates from PhysicalPnp.IsingLocalHierarchy

def candidate (src : Word) (x : Bits n) : Bool :=
  match HistoryCNF.parse src with
  | none => false
  | some F => F.eval (fun j=>if h : j<n then x ⟨j,h⟩ else false)

theorem serialized (F : Std.Sat.CNF (Fin n)) (x : Bits n) :
    candidate (HistoryCNF.serialize F) x=F.eval x := by
  simp only [candidate,HistoryCNF.parse_serialize,Std.Sat.CNF.eval_relabel]
  congr 1
  funext j
  simp [Function.comp_def]

theorem marked_file (w : Bits (n+1)) : candidate (raw w (w 0))=single w := by
  funext x
  rw [raw,serialized]
  apply Bool.eq_iff_iff.mpr
  simp [QuantumSearchDecisionRaw.accepts,single]

theorem empty_file (w : Bits (n+1)) : (candidate (raw w (!w 0)) : Bits (n+1)→Bool)=empty := by
  funext x
  rw [raw,serialized]
  apply Bool.eq_iff_iff.mpr
  simp [QuantumSearchDecisionRaw.accepts,empty]

noncomputable section
variable {A K H : Type*} [Fintype A] [DecidableEq A]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The only input-dependent gate reads the specified SAT candidate
predicate. The held memory may encode the shared signs of each pair. -/
theorem file_bound (d : Device A (Bits (n+1)) K) (θ : ℕ→ℝ) (t : ℕ)
    (m : Measurement (State (Bits (n+1)) K) H) (z : Bits (n+1)→Memory A) (unit : ∀w,‖z w‖=1)
    (yes : ∀w,4/5≤probability m (finalState d θ (candidate (raw w (w 0))) t (z w)))
    (no : ∀w,probability m (finalState d θ (candidate (raw w (!w 0))) t (z w))≤1/5) :
    (2:ℝ)^(n+1)≤5*Fintype.card A*chordCost θ t^2 := by
  simp only [marked_file] at yes
  simp only [empty_file] at no
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using
    register d θ t m z unit yes no

theorem file_time [Nonempty A] (d : Device A (Bits (n+1)) K) (energy duration : ℕ→ℝ) (hbar cap : ℝ)
    (hb : 0<hbar) (t : ℕ) (times : ∀j<t,0≤duration j) (strengths : ∀j<t,|energy j|≤cap)
    (m : Measurement (State (Bits (n+1)) K) H) (z : Bits (n+1)→Memory A) (unit : ∀w,‖z w‖=1)
    (yes : ∀w,4/5≤probability m (finalState d (angles energy duration hbar) (candidate (raw w (w 0))) t (z w)))
    (no : ∀w,probability m (finalState d (angles energy duration hbar) (candidate (raw w (!w 0))) t (z w))≤1/5) :
    Real.sqrt ((2:ℝ)^(n+1)/(5*Fintype.card A))*hbar≤cap*elapsed duration t := by
  have h := file_bound _ _ _ _ _ unit yes no
  have bound : ((2^(n+1):ℕ):ℝ)≤5*Fintype.card A*chordCost (angles energy duration hbar) t^2 := by
    simpa using h
  simpa using time_bound energy duration hbar cap hb Fintype.card_pos t times strengths bound

/-- The combined dimension and squared action dominates every fixed
polynomial in the original bit count for uniformly reliable readers. -/
theorem file_scale (C k : ℕ) : ∃threshold,∀n≥threshold,∀(w : Bits (n+1)) (b : Bool) (D : ℕ) (a : ℝ),
    (2:ℝ)^(n+1)≤5*D*a^2 → (C:ℝ)*((raw w b).length+1)^k<D*a^2 := by
  obtain ⟨start,past⟩ := Filter.eventually_atTop.mp (pow_dominates (5*C*24^k) (2*k))
  refine ⟨start,fun n hn w b D a h=>?_⟩
  have growth : 5*(C*((raw w b).length+1)^k)<2^(n+1) := calc
    _ ≤ 5*(C*(24*(n+1)^2)^k) := by gcongr; exact QuantumSearchDecisionRaw.file_size w b
    _ = (5*C*24^k)*(n+1)^(2*k) := by rw [mul_pow,pow_mul]; ring
    _ < _ := past (n+1) (by omega)
  have strict : 5*((C:ℝ)*((raw w b).length+1)^k)<(2:ℝ)^(n+1) := by exact_mod_cast growth
  linarith

/-- One-dimensional held advice on the 100-address-bit file family. -/
theorem hundred (d : Device Unit (Bits 100) K) (θ : ℕ→ℝ) (t : ℕ)
    (m : Measurement (State (Bits 100) K) H) (z : Bits 100→Memory Unit) (unit : ∀w,‖z w‖=1)
    (yes : ∀w,4/5≤probability m (finalState d θ (candidate (raw w (w 0))) t (z w)))
    (no : ∀w,probability m (finalState d θ (candidate (raw w (!w 0))) t (z w))≤1/5) :
    500000000000000<action θ t := by
  have limit := file_bound (n:=99) d θ t m z unit yes no
  have cost := pow_le_pow_left₀ (chordCost_nonneg θ t) (chordCost_le_action θ t) 2
  norm_num at limit
  by_contra! small
  have smallSq := pow_le_pow_left₀ (action_nonneg θ t) small 2
  norm_num at smallSq
  linarith

/-- Matrix Born readout with any target-dependent PSD trace-one held
advice that is shared between the marked and empty files of each pair. -/
theorem density_file_bound {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (d : Device A (Bits (n+1)) K) (θ : ℕ→ℝ) (t : ℕ)
    (m : Measurement (State (Bits (n+1)) K) Y) (ρ : Bits (n+1)→QuantumSearchMixedAdvice.Density A)
    (yes : ∀w,4/5≤born d θ (candidate (raw w (w 0))) t m (ρ w).op)
    (no : ∀w,born d θ (candidate (raw w (!w 0))) t m (ρ w).op≤1/5) :
    (2:ℝ)^(n+1)≤5*Fintype.card A*chordCost θ t^2 := by
  simp only [marked_file] at yes
  simp only [empty_file] at no
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using
    density_register d θ t m ρ yes no

/-- The threshold depends only on the requested input-length polynomial.
The apparatus, held advice, finite pulse count and angles may vary with width. -/
theorem density_file_scale (C k : ℕ) : ∃threshold,∀n≥threshold,
    ∀ (A K Y : Type*) [Fintype A] [DecidableEq A] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (d : Device A (Bits (n+1)) K)
    (θ : ℕ→ℝ) (t : ℕ) (m : Measurement (State (Bits (n+1)) K) Y)
    (ρ : Bits (n+1)→QuantumSearchMixedAdvice.Density A),
    (∀w,4/5≤born d θ (candidate (raw w (w 0))) t m (ρ w).op) →
    (∀w,born d θ (candidate (raw w (!w 0))) t m (ρ w).op≤1/5) →
    ∀(w : Bits (n+1)) (b : Bool),(C:ℝ)*((raw w b).length+1)^k<Fintype.card A*action θ t^2 := by
  obtain ⟨start,past⟩ := file_scale C k
  refine ⟨start,fun n large A K Y _ _ _ _ _ _ d θ t m ρ yes no w b=>?_⟩
  apply past n large w b (Fintype.card A) (action θ t)
  have source : ((2^(n+1):ℕ):ℝ)≤5*Fintype.card A*chordCost θ t^2 := by
    simpa using density_file_bound d θ t m ρ yes no
  simpa using action_bound θ t source

theorem ordinary (w : Bits (n+1)) (b : Bool) :
    QuantumSearchDecisionBits.ordinary (raw w b)=HistoryCNF.binarySATLanguage (raw w b) :=
  QuantumSearchDecisionBits.two_reads w b

end
end PhysicalPnp.QuantumSearchPulse
