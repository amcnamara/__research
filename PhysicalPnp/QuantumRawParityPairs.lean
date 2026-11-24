import PhysicalPnp.QuantumRawParityPairsModes
import PhysicalPnp.QuantumRawParityPairsSetup

/-! A fully coherent parity algorithm in the same reader model as the raw
lower bound. Each path accumulates one sign per call. Input-independent
permutations move the two paths between pairs. Only the final relative phase
is measured. The public address-table setup and propagation time are
separate from this count of oracle invocations. -/
namespace PhysicalPnp.QuantumRawParityPairs
open QuantumSearchHybrid (State Reader pack)
open QuantumSearchDecision (Measurement probability)
open QuantumRawParity (Address Bits rawBit run xorGate)
open private branch from PhysicalPnp.QuantumRawParityPairsModes
noncomputable section
variable {I K : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def route (home : Ports I) (pairs : List (Ports I)) (t : ℕ) := pairs[t]?.getD home

def reader (ports : ℕ→Ports I) (u : K) (unit : ‖u‖=1) : Reader I K where
  start := ray (ports 0) u false false
  unit := ray_unit _ _ unit ..
  step t := move (transfer (ports t) (ports (t+1)))

def tally (file : I→Bool) (ports : ℕ→Ports I) : ℕ→Bool×Bool
  | 0 => (false,false)
  | t+1 => let q:=tally file ports t
           (q.1 ^^ file (ports t).left,q.2 ^^ file (ports t).right)

theorem state_after (ports : ℕ→Ports I) (u : K) (unit : ‖u‖=1) (gate : Bool→K→ₗᵢ[ℂ]K)
    (eigen : ∀b,gate b u=if b then -u else u) (file : I→Bool) (t : ℕ) :
    let q:=tally file ports t
    run (reader ports u unit) (fun _ _=>gate) file t=ray (ports t) u q.1 q.2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp only at ih ⊢
    rw [run,ih,query_ray gate u eigen]
    exact move_ray ..

omit [Fintype I] [DecidableEq I] in
private theorem append_parity (file : I→Bool) (xs ys : List (Ports I)) :
    parity file (xs++ys)=(parity file xs ^^ parity file ys) := by
  induction xs with
  | nil => simp [parity]
  | cons p xs ih =>
    change ((file p.left ^^ file p.right) ^^ parity file (xs++ys))=
      (((file p.left ^^ file p.right) ^^ parity file xs) ^^ parity file ys)
    simp only [ih,Bool.xor_assoc]

omit [Fintype I] [DecidableEq I] in
private theorem accumulated (file : I→Bool) (home : Ports I) (xs : List (Ports I)) (t : ℕ) (valid : t≤xs.length) :
    let q:=tally file (route home xs) t
    (q.1 ^^ q.2)=parity file (xs.take t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have prev : t<xs.length := by omega
    have address : route home xs t=xs[t] := by simp [route,List.getElem?_eq_getElem prev]
    have regroup : ∀a b c d : Bool,((a ^^ c) ^^ (b ^^ d))=((a ^^ b) ^^ (c ^^ d)) := by decide
    dsimp only [tally]
    rw [address,regroup,ih prev.le,List.take_succ_eq_append_getElem prev,append_parity]
    simp [parity]

theorem completed (file : I→Bool) (home : Ports I) (pairs : List (Ports I)) (u : K) (unit : ‖u‖=1)
    (gate : Bool→K→ₗᵢ[ℂ]K) (eigen : ∀b,gate b u=if b then -u else u) :
    probability (detect home u unit)
      (run (reader (route home pairs) u unit) (fun _ _=>gate) file pairs.length)=
        if parity file pairs then 1 else 0 := by
  have final : route home pairs pairs.length=home := by simp [route]
  have all := accumulated file home pairs pairs.length le_rfl
  rw [List.take_length] at all
  rw [state_after _ _ unit _ eigen]
  rw [final,detected,all]

def phaseReader (m : ℕ) := reader (route (framing m) (schedule m)) (1:ℂ) (by simp)
def phaseTest (m : ℕ) := detect (framing m) (1:ℂ) (by simp)

/-- Without an answer qubit the oracle acts by a sign on the addressed mode. -/
theorem phase_exact (x : Bits m) :
    probability (phaseTest m) (run (phaseReader m) (fun _ _=>phaseGate) (rawBit x) ((m+1)/2))=
      if HistoryCNF.binarySATLanguage (QuantumRawParity.word x) then 1 else 0 := by
  rw [←calls m,←schedule_parity]
  exact completed _ _ _ _ (by simp) _ (fun b=>rfl)

private def answerPorts : Ports Bool := ⟨false,true,by decide⟩

/-- A single normalized |−⟩ answer qubit turns an XOR query into the same
phase query. It is reused for all pairs. -/
def minus : State Bool ℂ := ray answerPorts (1:ℂ) false true

theorem minus_unit : ‖minus‖=1 := ray_unit answerPorts _ (by simp) ..

theorem kickback (b : Bool) : xorGate b minus=if b then -minus else minus := by
  ext i
  cases b <;> cases i <;> simp [xorGate,minus,ray,answerPorts,pack,branch,PiLp.neg_apply,Bool.xor]

def bitReader (m : ℕ) := reader (route (framing m) (schedule m)) minus minus_unit
def bitTest (m : ℕ) := detect (framing m) minus minus_unit

theorem xor_exact (x : Bits m) :
    probability (bitTest m) (run (bitReader m) (fun _ _=>xorGate) (rawBit x) ((m+1)/2))=
      if HistoryCNF.binarySATLanguage (QuantumRawParity.word x) then 1 else 0 := by
  rw [←calls m,←schedule_parity]
  exact completed _ _ _ _ minus_unit xorGate kickback

/-- Feasibility at a budget means the reader can use fewer than that many
calls. The witness already works with one answer qubit and scalar workspace. -/
def Reliable (m budget : ℕ) := ∃t≤budget,∃r : Reader (Address m) (State Bool ℂ),
  ∃test : Measurement (State (Address m) (State Bool ℂ)) ℂ,∀x : Bits m,
    let p:=probability test (run r (fun _ _=>xorGate) (rawBit x) t)
    if HistoryCNF.binarySATLanguage (QuantumRawParity.word x) then 2/3≤p else p≤1/3

theorem sharp (m budget : ℕ) : Reliable m budget ↔ (m+1)/2≤budget := by
  constructor
  · rintro ⟨t,cap,r,test,ok⟩
    have bound := QuantumRawParity.coherent_bit_lower r test t
      (fun x h=>by simpa only [h,if_true] using ok x)
      (fun x h=>by simpa only [h,if_false,Bool.false_eq_true] using ok x)
    omega
  · intro enough
    refine ⟨_,enough,bitReader m,bitTest m,fun x=>?_⟩
    dsimp only
    rw [xor_exact]
    cases HistoryCNF.binarySATLanguage (QuantumRawParity.word x) <;> norm_num

end
end PhysicalPnp.QuantumRawParityPairs
