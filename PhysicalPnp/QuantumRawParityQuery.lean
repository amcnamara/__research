import PhysicalPnp.QuantumRawParityDegree
import PhysicalPnp.QuantumSearchDecision

/-! Each address controls a work-space isometry by the raw bit at that
address. The operations between oracle calls may mix all addresses and the
entire work space. The initial state and all these operations are independent
of the program signs. The standard reversible output-bit oracle is included. -/
namespace PhysicalPnp.QuantumRawParity
open QuantumSearchHybrid (State Reader pack)
open QuantumSearchDecision (Measurement probability)
open ClauseOverlapLadder (total)
noncomputable section
variable {I K H : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def query (gate : I→Bool→K→ₗᵢ[ℂ]K) (file : I→Bool) (v : State I K) : State I K :=
  pack (fun i=>gate i (file i) (v i))

private def atSite (i : I) (z : K) : State I K := pack (fun j=>if j=i then z else 0)

private theorem assemble (f : I→K) : (∑i,atSite i (f i))=pack f := by
  ext j
  rw [QuantumSearchRegister.at_sum]
  change (∑i,if j=i then f i else 0)=f j
  simp

omit [DecidableEq I] in
theorem query_norm (gate : I→Bool→K→ₗᵢ[ℂ]K) (file : I→Bool) (v : State I K) :
    ‖query gate file v‖=‖v‖ := by
  have eq : ‖query gate file v‖^2=‖v‖^2 := by
    simp only [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl (fun i _=>congrArg (·^2) ((gate i (file i)).norm_map _))
  nlinarith only [eq,norm_nonneg (query gate file v),norm_nonneg v]

theorem query_degree (gate : I→Bool→K→ₗᵢ[ℂ]K) (file : Bits m→I→Bool)
    (localBit : ∀i,∃s : Finset (Fin m),s.card≤1 ∧ Depends s (fun x=>file x i))
    {v : Bits m→State I K} (old : Degree d v) : Degree (d+1) (fun x=>query gate (file x) (v x)) := by
  have part (i : I) : Degree (d+1) (fun x=>atSite i (gate i (file x i) (v x i))) := by
    obtain ⟨s,small,stable⟩ := localBit i
    refine old.control _ s small stable (fun b z=>atSite i (gate i b (z i))) ?_
    intro b u w
    ext j
    by_cases same : j=i <;> simp [atSite,pack,same,map_add,PiLp.add_apply]
  have combined := Degree.sum Finset.univ (fun i x=>atSite i (gate i (file x i) (v x i))) (fun i _=>part i)
  simpa only [assemble,query] using combined

def run (r : Reader I K) (gate : ℕ→I→Bool→K→ₗᵢ[ℂ]K) (file : I→Bool) : ℕ→State I K
  | 0 => r.start
  | t+1 => r.step t (query (gate t) file (run r gate file t))

theorem degree_after (r : Reader I K) (gate : ℕ→I→Bool→K→ₗᵢ[ℂ]K) (file : Bits m→I→Bool)
    (localBit : ∀i,∃s : Finset (Fin m),s.card≤1 ∧ Depends s (fun x=>file x i)) (t : ℕ) :
    Degree t (fun x=>run r gate (file x) t) := by
  induction t with
  | zero => exact Degree.constant 0 _
  | succ t ih => exact (query_degree (gate t) file localBit ih).map (r.step t) (map_add _)

omit [DecidableEq I] in
theorem normalized (r : Reader I K) (gate : ℕ→I→Bool→K→ₗᵢ[ℂ]K) (file : I→Bool) (t : ℕ) :
    ‖run r gate file t‖=1 := by
  induction t with
  | zero => exact r.unit
  | succ t ih => simpa only [run,LinearIsometry.norm_map,query_norm] using ih

theorem born_degree (r : Reader I K) (gate : ℕ→I→Bool→K→ₗᵢ[ℂ]K) (file : Bits m→I→Bool)
    (localBit : ∀i,∃s : Finset (Fin m),s.card≤1 ∧ Depends s (fun x=>file x i))
    (test : Measurement (State I K) H) (t : ℕ) :
    Degree (t+t) (fun x=>probability test (run r gate (file x) t)) := by
  have output := (degree_after r gate file localBit t).map test.accept (map_add _)
  have sq := output.combine output (fun (u v : H)=>(@inner ℂ H _ u v).re)
    (by intro u v w; simp [inner_add_left]) (by intro u v w; simp [inner_add_right])
  have norm (z : H) : (@inner ℂ H _ z z).re=‖z‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) z
  simpa only [norm,probability] using sq

theorem lower (r : Reader I K) (gate : ℕ→I→Bool→K→ₗᵢ[ℂ]K) (file : Bits m→I→Bool)
    (localBit : ∀i,∃s : Finset (Fin m),s.card≤1 ∧ Depends s (fun x=>file x i))
    (test : Measurement (State I K) H) (t : ℕ) (center : ℝ)
    (yes : ∀x,total x=true → center<probability test (run r gate (file x) t))
    (no : ∀x,total x=false → probability test (run r gate (file x) t)<center) : m≤2*t := by
  simpa only [two_mul] using parity_degree (born_degree r gate file localBit test t) center yes no

/-- On an answer qubit with arbitrary additional work, this is precisely
the local action |b,z⟩ ↦ |b XOR value,z⟩ at the selected address. -/
def xorGate (value : Bool) : State Bool K→ₗᵢ[ℂ]State Bool K where
  toFun v := pack (fun b=>v (b ^^ value))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := by
    have eq : ‖pack (fun b=>v (b ^^ value))‖^2=‖v‖^2 := by
      rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
      simp only [Fintype.sum_bool]
      cases value
      · rfl
      · exact add_comm _ _
    change ‖pack (fun b=>v (b ^^ value))‖=‖v‖
    nlinarith only [eq,norm_nonneg (pack (fun b=>v (b ^^ value))),norm_nonneg v]

theorem xorGate_twice (value : Bool) (v : State Bool K) : xorGate value (xorGate value v)=v := by
  ext b
  cases value <;> cases b <;> rfl

end
end PhysicalPnp.QuantumRawParity
