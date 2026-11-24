import PhysicalPnp.VerifierMaskHornSelectWork
import PhysicalPnp.VerifierMaskHornEmit
import PhysicalPnp.ClauseLocalBlocksPack
import PhysicalPnp.FixedSearchDelay

/-! One public algorithm takes a raw word and a search depth, parses it,
discovers and applies its deletion set, and writes an accepted occurrence
mask. The work is a fixed polynomial in raw length times 4^k. For every
fixed power promise on accepting multiplicity a logarithmic depth suffices. -/
namespace PhysicalPnp.VerifierMaskHornSelect

open ClauseEnergyPolynomial (Meter)
open private power_size_upper from PhysicalPnp.FixedSearchDelay

def rawMeter (k : ℕ) (x : Word) : Meter (Option Word) :=
  let t := ClauseLocalBlocks.parsePacked x
  match t.value with
  | none => ⟨none,t.work+1⟩
  | some p =>
    let s := denseMeter p.formula k
    match s.value with
    | none => ⟨none,t.work+s.work+1⟩
    | some v =>
      let w := VerifierMaskHornEmit.emit x p v
      ⟨some w.value,t.work+s.work+w.work+1⟩

theorem rawMeter_value (k : ℕ) (x : Word) : (rawMeter k x).value=recover k x := by
  cases parsed : SpectralRawFormula.parse x with
  | none => simp [rawMeter,recover,ClauseLocalBlocks.parsePacked_value,parsed]
  | some p =>
    cases h : dense p.formula k <;>
      simp [rawMeter,recover,ClauseLocalBlocks.parsePacked_value,parsed,denseMeter_value,h,VerifierMaskHornEmit.emit_eq _ _ _ parsed]

def rawScale (L : ℕ) := 35*(L+1)^3+denseScale L+(9*L+3)+1

theorem rawMeter_work (k : ℕ) (x : Word) : (rawMeter k x).work≤rawScale x.length*4^k := by
  let L := x.length
  have cap : 1≤4^k := Nat.one_le_pow _ _ (by decide)
  have one (b : ℕ) : b≤b*4^k := by simpa using Nat.mul_le_mul_left b cap
  have prep := (ClauseLocalBlocks.parsePacked_work x).trans (one _)
  have expand : rawScale L*4^k=(35*(L+1)^3)*4^k+denseScale L*4^k+(9*L+3)*4^k+4^k := by
    unfold rawScale
    ring
  change _≤rawScale L*4^k
  rw [expand]
  change _≤(35*(x.length+1)^3)*4^k+denseScale x.length*4^k+(9*x.length+3)*4^k+4^k
  simp only [rawMeter,ClauseLocalBlocks.parsePacked_value]
  cases p : SpectralRawFormula.parse x with
  | none => dsimp only; omega
  | some t =>
    have s:=denseMeter_work x t p k
    cases found : (denseMeter t.formula k).value with
    | none => simp only [found]; omega
    | some v =>
      have output:=(VerifierMaskHornEmit.emit_work x t v p).trans (one _)
      simp only [found]
      omega

/-- The calibration polynomial is independent of the formula, model,
physical multiplicity and chosen depth. Its coefficients are natural. -/
noncomputable def scalePolynomial : Polynomial ℕ :=
  let x := Polynomial.X
  let n := x*2
  let m := x+x^2
  let a := 2*n+(2*(2*n+1))*m
  let t := n+n+2
  let f := (a+1)*(t*a)+a*(a*a)+(t+1)*((a+1)*t)+((t+1)*(a+1)+t+1)*(a+1)+3*(a+1)*(a+1)
  let cut := f+a+n+n+12*(n+1)^2
  let horn := (x+1)*(3*x+x+5)+7*x+6*x+8+2*(x+1)
  let d := (8*x^2+26*x+3)+(1+4*x)*cut+16*(x+1)^3+(x+1)*(x+6)+horn
  35*(x+1)^3+d+(9*x+3)+1

@[simp] theorem scale_eval (L : ℕ) : scalePolynomial.eval L=rawScale L := by
  simp [scalePolynomial,rawScale,denseScale,cutBudget,hornBudget,VerifierCoverRelax.workBound,
    VerifierCoverRelax.arcCount,VerifierCoverRelax.heavy,SignedCutFlow.flowBound,VerifierCoverSearch.nodeReserve,
    VerifierMaskHornGraph.graphBound,decodeReserve,VerifierMaskHornRecovery.branchBudget]

def promiseDepth (c L : ℕ) := c*(L+1).size

theorem promise_threshold (c L M : ℕ) (bound : M≤(L+1)^c) : M<2^(promiseDepth c L+2)-1 := by
  have h:=bound.trans (Nat.pow_le_pow_left (Nat.lt_size_self (L+1)).le c)
  have positive : 0<(2^((L+1).size))^c := by positivity
  rw [promiseDepth,Nat.mul_comm c,pow_add,pow_mul]
  omega

theorem promise_power (c L : ℕ) : 4^(promiseDepth c L)≤(2*(L+1))^(2*c) := by
  calc
    _ = (2^((L+1).size))^(2*c) := by
      rw [promiseDepth,←show (2:ℕ)^2=4 by decide,←pow_mul,←pow_mul]
      congr 1
      ring
    _ ≤ _ := Nat.pow_le_pow_left (power_size_upper L) _

noncomputable def promiseClock (c : ℕ) := scalePolynomial*(2*(Polynomial.X+1))^(2*c)

theorem promised_work (c : ℕ) (x : Word) :
    (rawMeter (promiseDepth c x.length) x).work≤(promiseClock c).eval x.length := by
  apply (rawMeter_work ..).trans
  simpa [promiseClock] using Nat.mul_le_mul_left (rawScale x.length) (promise_power c x.length)

/-- No instances require no promise. On yes instances the comparison is
with the number of masks that the verifier actually accepts on this file. -/
theorem promised_answer (c : ℕ) (x : Word)
    (yes_bound : HistoryCNF.binarySATLanguage x=true → Nat.card (VerifierProjectionLine.Fiber x true)≤(x.length+1)^c) :
    (rawMeter (promiseDepth c x.length) x).value.isSome=HistoryCNF.binarySATLanguage x := by
  apply Bool.eq_iff_iff.mpr
  rw [rawMeter_value]
  constructor
  · intro h
    obtain ⟨w,f⟩:=Option.isSome_iff_exists.mp h
    exact (BinarySATGrammar.sat_iff x).mpr ⟨w,(BinarySATMembership.accepts_iff x w).mp (recover_sound _ _ _ f)⟩
  · intro yes
    exact (small_fiber _ _ (promise_threshold c _ _ (yes_bound yes))).mpr yes

end PhysicalPnp.VerifierMaskHornSelect
