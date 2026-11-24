import PhysicalPnp.QuantumSearchDecisionRaw
import PhysicalPnp.QuantumSearchDecisionRegister
import PhysicalPnp.IsingLocalHierarchy

/-! On polynomial-size signed SAT files the dimension-times-squared-query
product for the verifier-only decision exceeds every polynomial in the
actual input bit length. A single ordinary native scanner handles the same
entire family. -/

namespace PhysicalPnp.QuantumSearchDecisionRaw

open QuantumCoolingPinned (Bits)
open QuantumSearchHybrid (State run)
open private pow_dominates from PhysicalPnp.IsingLocalHierarchy

/-- A query applies the phase precisely to actual satisfying assignments. -/
noncomputable def phase {K : Type*} [Neg K] (w : Bits (n+1)) (b : Bool)
    (v : State (Bits (n+1)) K) : State (Bits (n+1)) K :=
  QuantumSearchHybrid.pack fun x=>if (formula w b).eval x then -(v x) else v x

theorem marked_phase {K : Type*} [NormedAddCommGroup K] (w : Bits (n+1))
    (v : State (Bits (n+1)) K) : phase w (w 0) v=QuantumSearchHybrid.flip w v := by
  ext x
  simp [phase,QuantumSearchHybrid.flip,QuantumSearchHybrid.pack,accepts]

theorem empty_phase {K : Type*} [NormedAddCommGroup K] (w : Bits (n+1))
    (v : State (Bits (n+1)) K) : phase w (!w 0) v=v := by
  ext x
  simp [phase,QuantumSearchHybrid.pack,accepts]

theorem file_size (w : Bits (n+1)) (b : Bool) : (raw w b).length+1≤24*(n+1)^2 := by
  have cap := HistoryCNF.serialize_length (formula w b)
  change (raw w b).length≤_ at cap
  have rows : LocalCNF.records (formula w b)=2*(n+1)+2 := by
    rw [formula,LocalCNF.records_append,QuantumCoolingPinned.records]
    rfl
  have digits : (n+1).size≤n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  rw [rows] at cap
  have expanded := cap.trans (Nat.add_le_add_left (Nat.mul_le_mul_right (2*(n+1)+2)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 digits) 3)) 1)
  nlinarith

/-- The quantifiers include even nonuniform query circuits of every width.
The retained dimension d and number of calls t may depend on the width. -/
theorem exceeds (C k : ℕ) : ∃threshold, ∀n≥threshold,∀(w : Bits (n+1)) (b : Bool) (d t : ℕ),
    2^(n+1)≤20*d*t^2 → C*((raw w b).length+1)^k<d*t^2 := by
  obtain ⟨base,beyond⟩ := Filter.eventually_atTop.mp (pow_dominates (20*C*24^k) (2*k))
  refine ⟨base,fun n large w b d t bound=>?_⟩
  have h : 20*(C*((raw w b).length+1)^k)<2^(n+1) := calc
    _ ≤ 20*(C*(24*(n+1)^2)^k) := by gcongr; exact file_size w b
    _ = (20*C*24^k)*(n+1)^(2*k) := by rw [mul_pow,pow_mul]; ring
    _ < _ := beyond (n+1) (by omega)
  rw [Nat.mul_assoc] at bound
  omega

/-- End-to-end statement for arbitrary nonorthogonal pure side records.
The program receives the same memory state on each marked/empty pair. -/
theorem full_resource {K H : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [NormedAddCommGroup H] [NormedSpace ℂ H] (C k : ℕ) :
    ∃threshold,∀n≥threshold,∀(A : Type*) [Fintype A] [DecidableEq A]
    (d : QuantumSearchRegister.Device A (Bits (n+1)) K)
    (z : Bits (n+1)→QuantumSearchRegister.Memory A) (unit : ∀i,‖z i‖=1)
    (m : QuantumSearchDecision.Measurement (State (Bits (n+1)) K) H) (t : ℕ),
    (∀i,4/5≤QuantumSearchDecision.probability m (run (QuantumSearchRegister.reader d (z i) (unit i)) (some i) t)) →
    (∀i,QuantumSearchDecision.probability m (run (QuantumSearchRegister.reader d (z i) (unit i)) none t)≤1/5) →
    ∀(w : Bits (n+1)) (b : Bool),C*((raw w b).length+1)^k<Fintype.card A*t^2 := by
  obtain ⟨start,h⟩ := exceeds C k
  refine ⟨start,fun n large A _ _ d z unit m t yes no w b=>h n large w b _ t ?_⟩
  have bound := QuantumSearchDecision.register d z unit m t yes no
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at bound
  exact_mod_cast bound

end PhysicalPnp.QuantumSearchDecisionRaw
