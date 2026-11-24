import PhysicalPnp.VerifierMaskHornClock

/-! A single total search with no multiplicity bound or satisfying model
supplied. On each yes file it pays at most a quadratic factor in that
file's actual number of compatible preparations. On no files it may
reach the exhaustive cutoff. -/
namespace PhysicalPnp.VerifierMaskHornSelect

open ClauseEnergyPolynomial (Meter)
open VerifierProjectionLine (Fiber)
open private power_size_upper from PhysicalPnp.FixedSearchDelay

/-- Reuse the first success. One continuation step is charged even when
an earlier search has already produced its answer. -/
def through (x : Word) : ℕ → Meter (Option Word)
  | 0 => rawMeter 0 x
  | k+1 =>
    let past := through x k
    if past.value.isSome then ⟨past.value,past.work+1⟩ else
      let now := rawMeter (k+1) x
      ⟨now.value,past.work+now.work+1⟩

private theorem through_sound (x : Word) (k : ℕ) (w : Word) (found : (through x k).value=some w) :
    BinarySATVerifier.accepts x w=true := by
  induction k with
  | zero => exact recover_sound 0 x w (by simpa [through,rawMeter_value] using found)
  | succ k ih =>
    by_cases has : (through x k).value.isSome=true
    · exact ih (by simpa [through,has] using found)
    · exact recover_sound (k+1) x w (by simpa [through,has,rawMeter_value] using found)

private theorem at_depth (x : Word) (k : ℕ) (hit : (recover k x).isSome=true) :
    (through x k).value.isSome=true := by
  cases k with
  | zero => simpa [through,rawMeter_value] using hit
  | succ k => by_cases earlier : (through x k).value.isSome=true <;> simp [through,earlier,rawMeter_value,hit]

private theorem after_hit (x : Word) (k : ℕ) (hit : (through x k).value.isSome=true) (d : ℕ) :
    (through x (k+d)).value=(through x k).value ∧ (through x (k+d)).work=(through x k).work+d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have present : (through x (k+d)).value.isSome=true := ih.1 ▸ hit
    rw [Nat.add_succ,through,if_pos present]
    exact ⟨ih.1,congrArg (·+1) ih.2⟩

private theorem through_work (x : Word) (k : ℕ) : (through x k).work≤2*(rawScale x.length+1)*4^k := by
  induction k with
  | zero =>
    have h := rawMeter_work 0 x
    simp only [through,pow_zero,mul_one] at h ⊢
    omega
  | succ k ih =>
    let p := rawScale x.length
    let z := 4^k
    have h := rawMeter_work (k+1) x
    have positive : 1≤z := Nat.one_le_pow _ _ (by decide)
    have now : (rawMeter (k+1) x).work≤4*(p*z) :=
      h.trans_eq (by unfold p z; rw [pow_succ]; ring)
    have before : (through x k).work≤2*(p*z)+2*z := ih.trans_eq (by dsimp [p,z]; ring)
    have out : 2*(rawScale x.length+1)*4^(k+1)=8*(p*z)+8*z := by dsimp [p,z]; rw [pow_succ]; ring
    rw [out,through]
    split <;> dsimp only <;> omega

/-- File length is an unconditional upper cutoff. -/
def adaptive (x : Word) : Meter (Option Word) :=
  let a:=through x x.length
  ⟨a.value,a.work+x.length+1⟩

theorem adaptive_sound (x w : Word) (h : (adaptive x).value=some w) :
    BinarySATVerifier.accepts x w=true := through_sound x x.length w h

private theorem length_threshold (x : Word) : Nat.card (Fiber x true)<2^(x.length+2)-1 := by
  have bound:=(VerifierMaskEntropy.entropy_bound x).trans (Nat.pow_le_pow_right (by decide)
    (Nat.div_le_self x.length 3))
  have pos : 0<2^x.length := Nat.two_pow_pos _
  rw [pow_add]
  omega

theorem adaptive_answer (x : Word) : (adaptive x).value.isSome=HistoryCNF.binarySATLanguage x := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    obtain ⟨w,f⟩:=Option.isSome_iff_exists.mp h
    exact (BinarySATGrammar.sat_iff x).mpr ⟨w,(BinarySATMembership.accepts_iff x w).mp (adaptive_sound _ _ f)⟩
  · intro yes
    exact at_depth _ _ ((small_fiber _ _ (length_threshold x)).mpr yes)

private theorem size_threshold (M : ℕ) : M<2^(M.size+2)-1 := by
  have h:=Nat.lt_size_self M
  rw [pow_add]
  omega

private theorem size_factor (M : ℕ) : 4^M.size≤4*(M+1)^2 := by
  have h : 2^M.size≤2*(M+1) := by
    cases M with
    | zero => simp
    | succ m => exact (power_size_upper m).trans (by omega)
  calc
    _ = (2^M.size)^2 := by rw [←pow_mul,←show (2:ℕ)^2=4 by decide,←pow_mul,Nat.mul_comm]
    _ ≤ (2*(M+1))^2 := Nat.pow_le_pow_left h _
    _ = _ := by ring

theorem positive_work (x : Word) (yes : HistoryCNF.binarySATLanguage x=true) :
    (adaptive x).work≤2*x.length+1+8*(rawScale x.length+1)*(Nat.card (Fiber x true)+1)^2 := by
  let M:=Nat.card (Fiber x true)
  let k:=min x.length M.size
  have kl : k≤x.length := min_le_left ..
  have km : k≤M.size := min_le_right ..
  have small : M<2^(k+2)-1 := by
    by_cases order : x.length≤M.size
    · simpa only [k,min_eq_left order] using length_threshold x
    · simpa only [k,min_eq_right (by omega : M.size≤x.length)] using size_threshold M
  have yesK:=at_depth x k ((small_fiber k x small).mpr yes)
  have continued:=(after_hit x k yesK (x.length-k)).2
  rw [Nat.add_sub_of_le kl] at continued
  have runs:=(through_work x k).trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide) km).trans (size_factor M)))
  change _≤2*x.length+1+8*(rawScale x.length+1)*(M+1)^2
  have step : (through x k).work≤8*(rawScale x.length+1)*(M+1)^2 := runs.trans_eq (by ring)
  change (through x x.length).work+x.length+1≤_
  omega

end PhysicalPnp.VerifierMaskHornSelect
