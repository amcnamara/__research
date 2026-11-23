import PhysicalPnp.GroundReadoutGateCorruption
import Mathlib.Analysis.SpecificLimits.Basic

/-! Correctness on every exposed word requires distinguishing all
independently critical valid words from their single-block corruptions.
Both tests use the same finite public law over joint apparatus settings. -/

namespace PhysicalPnp.GroundReadoutGateTwoSided

open GroundReadoutGateSoundLower (Row Closed Valid accepted criticalWord critical_valid acceptance)
open GroundReadoutGateCorruption (fault fault_invalid badAccepted loss)

def Guarantees [Fintype I] (mass : I → ℚ) (R : I → Row b → Prop) (sign : Fin b → Bool)
    (α β : ℚ) : Prop :=
  (∀ x,Valid sign x → 1-α ≤ acceptance mass R x) ∧
    (∀ x,¬Valid sign x → acceptance mass R x ≤ β)

theorem fault_mass [Fintype I] (mass : I → ℚ) (R : I → Row b → Prop) (sign : Fin b → Bool) :
    ∑ p : GroundReadoutGateSoundLower.Word b × Fin b,acceptance mass R (fault sign p.1 p.2) =
      ∑ i,mass i*((badAccepted sign (R i)).card : ℚ) := by
  classical
  unfold acceptance
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter]
  simp [badAccepted,mul_comm]

private theorem balance (sign : Fin b → Bool) (R : Row b → Prop) (closed : Closed R) :
    ((b:ℚ)+4)*((accepted sign R).card:ℚ) ≤ ((badAccepted sign R).card:ℚ)+4*(3:ℚ)^b := by
  have cap : (accepted sign R).card ≤ 3^b := by
    simpa [Word] using Finset.card_le_univ (accepted sign R)
  have cast := (Nat.cast_le (α:=ℚ)).mpr (loss sign R closed)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub cap,Nat.cast_pow,Nat.cast_ofNat] at cast
  linarith only [cast]

/-- Averaging counts corruption pairs with multiplicity: the input that was
replaced and the index of the fault are both public test indices. -/
theorem tradeoff [Fintype I] (mass : I → ℚ) (nonneg : ∀ i,0≤mass i) (unit : ∑ i,mass i=1)
    (R : I → Row b → Prop) (sign : Fin b → Bool) (closed : ∀ i,Closed (R i))
    (α β : ℚ) (test : Guarantees mass R sign α β) : (b:ℚ)*(1-α-β) ≤ 4*α := by
  classical
  let good := ∑ w : GroundReadoutGateSoundLower.Word b,acceptance mass R (criticalWord sign w)
  let bad := ∑ p : GroundReadoutGateSoundLower.Word b × Fin b,acceptance mass R (fault sign p.1 p.2)
  have localLoss : ((b:ℚ)+4)*good ≤ bad+4*(3:ℚ)^b := calc
    _ = ∑ i,mass i*(((b:ℚ)+4)*((accepted sign (R i)).card:ℚ)) := by
      rw [show good = _ from GroundReadoutGateSoundLower.total_acceptance mass R sign,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i,mass i*(((badAccepted sign (R i)).card:ℚ)+4*(3:ℚ)^b) := by
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (balance sign (R i) (closed i)) (nonneg i)
    _ = _ := by
      simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,unit,one_mul,
        bad,fault_mass]
  have good_le : (3:ℚ)^b*(1-α) ≤ good := calc
    _ = ∑ _ : GroundReadoutGateSoundLower.Word b, (1-α) := by simp [GroundReadoutGateSoundLower.Word,mul_sub]
    _ ≤ _ := Finset.sum_le_sum fun w _ => test.1 _ (critical_valid sign w)
  have bad_le : bad ≤ (3:ℚ)^b*b*β := calc
    _ ≤ ∑ _ : GroundReadoutGateSoundLower.Word b × Fin b, β := Finset.sum_le_sum fun p _ => test.2 _ (fault_invalid sign p.1 p.2)
    _ = _ := by simp [GroundReadoutGateSoundLower.Word]
  have lower := mul_le_mul_of_nonneg_left good_le (by positivity : (0:ℚ)≤b+4)
  have scaled : (3:ℚ)^b*((b:ℚ)*(1-α-β)) ≤ (3:ℚ)^b*(4*α) := by
    linarith only [lower,localLoss,bad_le]
  exact le_of_mul_le_mul_left scaled (by positivity)

def lower (b : ℕ) : ℚ := (b:ℚ)/(2*b+4)

theorem symmetric [Fintype I] (mass : I → ℚ) (nonneg : ∀ i,0≤mass i) (unit : ∑ i,mass i=1)
    (R : I → Row b → Prop) (sign : Fin b → Bool) (closed : ∀ i,Closed (R i))
    (ε : ℚ) (test : Guarantees mass R sign ε ε) : lower b ≤ ε := by
  apply (div_le_iff₀ (by positivity : (0:ℚ)<2*b+4)).mpr
  linarith only [tradeoff mass nonneg unit R sign closed ε ε test]

theorem five_forbids [Fintype I] (mass : I → ℚ) (nonneg : ∀ i,0≤mass i) (unit : ∑ i,mass i=1)
    (R : I → Row b → Prop) (sign : Fin b → Bool) (closed : ∀ i,Closed (R i)) (five : 5≤b) :
    ¬ Guarantees mass R sign (1/3) (1/3) := by
  intro test
  have big : (5:ℚ)≤b := by exact_mod_cast five
  linarith only [big,tradeoff mass nonneg unit R sign closed (1/3) (1/3) test]

theorem deficit (b : ℕ) : 1/2-lower b=1/((b:ℚ)+2) := by
  unfold lower
  have h : (2*(b:ℚ)+4)≠0 := by positivity
  have k : ((b:ℚ)+2)≠0 := by positivity
  field_simp
  ring

open Filter Topology in
theorem tends_half : Tendsto (fun b : ℕ => (lower b : ℝ)) atTop (𝓝 (1/2)) := by
  have zero : Tendsto (fun b : ℕ => 1/((b:ℝ)+2)) atTop (𝓝 0) := by
    simpa using (tendsto_add_atTop_iff_nat 2).2 tendsto_one_div_atTop_nhds_zero_nat
  have forms (b : ℕ) : (lower b : ℝ) = 1/2 - 1/((b:ℝ)+2) := by
    have rat := deficit b
    rw [show lower b=1/2-1/((b:ℚ)+2) by linarith only [rat]]
    push_cast
    rfl
  simp_rw [forms]
  simpa only [sub_zero] using (tendsto_const_nhds (x:=(1/2:ℝ))).sub zero

/-- A public fair bit selects an always-passing or always-failing binary
probe before the exposed word is supplied. -/
def blind (setting : Bool) (_ : Row b) : Prop := setting=true

theorem blind_closed (setting : Bool) : Closed (blind (b:=b) setting) := fun _ _ _ h _ _ => h

theorem fair (x : Row b) : acceptance (fun _ : Bool => 1/2) blind x=1/2 := by
  classical
  simp [acceptance,Fintype.sum_bool,blind]

theorem fair_unit : (∑ _ : Bool, (1/2 : ℚ))=1 := by norm_num

theorem guess (sign : Fin b → Bool) : Guarantees (fun _ : Bool => 1/2) blind sign (1/2) (1/2) := by
  constructor <;> intro x _ <;> norm_num [fair]

/-- One hidden spin supplies the constant binary probe, including at b=0.
The exposed literal spins are otherwise unconstrained. -/
def blank (b : ℕ) : SignedCut.Network ((Fin b × Fin 3) ⊕ Unit) (Fin 0) :=
  ⟨Fin.elim0,Fin.elim0,Fin.elim0⟩

def probe (setting : Bool) : GroundReadoutMajority.Probe ((Fin b × Fin 3) ⊕ Unit) :=
  ⟨.inr (),.inr (),fun _ _ => setting⟩

theorem zero_energy (s : (Fin b × Fin 3) ⊕ Unit → Bool) :
    SignedGroundMedian.energy (blank b) (fun _ => 0) (fun _ _ => 0) s=0 := by
  simp [SignedGroundMedian.energy]

theorem blind_realized (setting : Bool) (x : Row b) : blind setting x ↔
    ∃ s, GroundReadoutMajority.Ground (blank b) (fun _ => 0) (fun _ _ => 0) 0
      (fun _ : Unit => probe setting) s ∧ GroundReadoutMajority.read Sum.inl (fun _ => false) s=x := by
  constructor
  · intro pass
    refine ⟨Sum.elim x (fun _ => false),⟨zero_energy _,fun _ => pass⟩,?_⟩
    funext i
    simp [GroundReadoutMajority.read]
  · rintro ⟨s,ok,_⟩
    exact ok.2 ()

/-- A setting either accepts outright, or inspects one gate with a prescribed
value for its incoming accumulator. -/
abbrev Setting (b : ℕ) := Option (Fin b × Bool)

def legalAt (sign : Fin b → Bool) (x : Row b) (i : Fin b) : Bool :=
  GroundReadoutGate.gate (sign i) (fun j => x (i,j))

def legalBlocks (sign : Fin b → Bool) (x : Row b) : Finset (Fin b) :=
  Finset.univ.filter (fun i => legalAt sign x i=true)

def inspect (sign : Fin b → Bool) : Setting b → Row b → Prop
  | none,_ => True
  | some (i,t),x => x (i,0)=t ∧ legalAt sign x i=true

/-- The selected block uses one one-site pin and one two-site truth table.
The other blocks' spins do not occur in these probes. -/
def inspectProbes (sign : Fin b → Bool) : Setting b → List (GroundReadoutMajority.Probe (Fin b × Fin 3))
  | none => []
  | some (i,t) => [⟨(i,0),(i,0),fun a _ => a==t⟩,⟨(i,1),(i,2),fun a c => c==(t || (a==sign i))⟩]

theorem probe_count (sign : Fin b → Bool) (s : Setting b) : (inspectProbes sign s).length ≤ 2 := by
  cases s with
  | none => simp [inspectProbes]
  | some p => rcases p with ⟨i,t⟩; rfl

theorem probes_spec (sign : Fin b → Bool) (s : Setting b) (x : Row b) :
    (∀ p∈inspectProbes sign s,p.test x=true) ↔ inspect sign s x := by
  cases s with
  | none => simp [inspectProbes,inspect]
  | some p =>
    rcases p with ⟨i,t⟩
    simp only [inspectProbes,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
      GroundReadoutMajority.Probe.test,beq_iff_eq,inspect,legalAt,GroundReadoutGate.gate]
    exact and_congr_right fun h => by rw [h]

theorem inspected_closed (sign : Fin b → Bool) (s : Setting b) : Closed (inspect sign s) := by
  intro x y z hx hy hz
  apply (probes_spec ..).mp
  intro p hp
  exact p.preserved x y z ((probes_spec ..).mpr hx p hp) ((probes_spec ..).mpr hy p hp)
    ((probes_spec ..).mpr hz p hp)

/-- The physical witness is the exposed assignment itself. All bonds are
absent and every unary energy is zero. -/
def free (b : ℕ) : SignedCut.Network (Fin b × Fin 3) (Fin 0) := ⟨Fin.elim0,Fin.elim0,Fin.elim0⟩

theorem inspected_realized (sign : Fin b → Bool) (s : Setting b) (x : Row b) : inspect sign s x ↔
    ∃ y, GroundReadoutMajority.Ground (free b) (fun _ => 0) (fun _ _ => 0) 0
      (fun j : Fin (inspectProbes sign s).length => (inspectProbes sign s).get j) y ∧
      GroundReadoutMajority.read id (fun _ => false) y=x := by
  have same (y : Row b) : GroundReadoutMajority.read id (fun _ => false) y=y :=
    funext fun j => Bool.false_xor (y j)
  have tests (y : Row b) : (∀ j : Fin (inspectProbes sign s).length, ((inspectProbes sign s).get j).test y=true) ↔
      inspect sign s y := by
    rw [←probes_spec]
    simp [List.forall_mem_iff_getElem,Fin.forall_iff]
  constructor
  · intro h
    exact ⟨x,⟨by simp [SignedGroundMedian.energy],(tests x).mpr h⟩,same x⟩
  · rintro ⟨y,ok,h⟩
    rw [same] at h
    exact h ▸ (tests y).mp ok.2

def weight (b : ℕ) (_ : Setting b) : ℚ := 1/(2*b+1)

theorem weight_nonneg (s : Setting b) : 0≤weight b s := by unfold weight; positivity

theorem weight_unit (b : ℕ) : (∑ s : Setting b,weight b s)=1 := by
  have den : 2*(b:ℚ)+1≠0 := by positivity
  simp [weight,Setting]
  field_simp
  ring

/-- Each legal block contributes exactly one compatible choice of its
incoming bit, and the always-passing setting contributes one more. -/
theorem inspect_rate (sign : Fin b → Bool) (x : Row b) :
    acceptance (weight b) (inspect sign) x = (((legalBlocks sign x).card:ℚ)+1)/(2*b+1) := by
  classical
  let u : ℚ := 1/(2*b+1)
  have pair (i : Fin b) : (∑ t : Bool,if inspect sign (some (i,t)) x then u else 0) =
      if legalAt sign x i then u else 0 := by
    cases h : x (i,0) <;> cases hit : legalAt sign x i <;> simp [Fintype.sum_bool,inspect,h,hit]
  change (∑ s : Setting b,if inspect sign s x then u else 0) = _
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  rw [if_pos (show inspect sign none x from True.intro)]
  simp only [pair]
  rw [← Finset.sum_filter]
  change u+∑ _ ∈ legalBlocks sign x,u=_
  simp only [Finset.sum_const,nsmul_eq_mul,u]
  ring

theorem valid_iff_all (sign : Fin b → Bool) (x : Row b) : Valid sign x ↔ (legalBlocks sign x).card=b := by
  have sizes : (legalBlocks sign x).card=b ↔ legalBlocks sign x=Finset.univ := by
    simpa only [Fintype.card_fin] using Finset.card_eq_iff_eq_univ (legalBlocks sign x)
  rw [sizes,Finset.eq_univ_iff_forall]
  simp [Valid,legalBlocks,legalAt]

def upper (b : ℕ) : ℚ := (b:ℚ)/(2*b+1)

theorem attainable (sign : Fin b → Bool) :
    Guarantees (weight b) (inspect sign) sign (upper b) (upper b) := by
  have den : (0:ℚ)<2*b+1 := by positivity
  constructor
  · intro x h
    rw [inspect_rate,(valid_iff_all ..).mp h,upper]
    apply le_of_eq
    field_simp
    ring
  · intro x h
    rw [inspect_rate,upper]
    apply (div_le_div_iff_of_pos_right den).mpr
    have less : (legalBlocks sign x).card < b := lt_of_le_of_ne
      (by simpa using Finset.card_le_univ (legalBlocks sign x)) (fun eq => h ((valid_iff_all ..).mpr eq))
    exact_mod_cast (show (legalBlocks sign x).card+1 ≤ b from less)

theorem attainable_deficit (b : ℕ) : 1/2-upper b=1/((4:ℚ)*b+2) := by
  unfold upper
  have h : (2*(b:ℚ)+1)≠0 := by positivity
  have k : (4*(b:ℚ)+2)≠0 := by positivity
  field_simp
  ring

end PhysicalPnp.GroundReadoutGateTwoSided
