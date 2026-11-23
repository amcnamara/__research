import PhysicalPnp.VerifierReadoutDecision

/-!
A relative probability code stores either zero or one dyadic exponent. The
encoder takes the exact rational probability as input. A physical report on
a raw verifier is specified separately by its accuracy contract.
-/

namespace PhysicalPnp.RelativeProbabilityCode

open LocalReferenceSpin (Formula)
open VerifierReadoutPrecision (record threshold sites Better)

def dyadic (k : ℕ) : ℚ := 1/(2:ℚ)^k

def Admissible (S : ℕ) (p : ℚ) := p = 0 ∨ dyadic S ≤ p ∧ p ≤ 1

/-- Ceiling of the base-two logarithm of the reciprocal. The logarithm is
computed from the bit length of the integer just below its natural ceiling. -/
def exponent (p : ℚ) :=
  let n := ⌈p⁻¹⌉₊
  if n ≤ 1 then 0 else (n-1).log2+1

theorem exponent_le (p : ℚ) (positive : 0 < p) (k : ℕ) : exponent p ≤ k ↔ dyadic k ≤ p := by
  let n := ⌈p⁻¹⌉₊
  have initial : exponent p ≤ k ↔ n ≤ 2^k := by
    change (if n ≤ 1 then 0 else (n-1).log2+1) ≤ k ↔ _
    by_cases one : n ≤ 1
    · have pos : 0 < (2:ℕ)^k := by positivity
      simp [one,show n ≤ 2^k by omega]
    · rw [if_neg one,Nat.succ_le_iff,Nat.log2_lt (by omega : n-1 ≠ 0)]
      omega
  rw [initial]
  change ⌈p⁻¹⌉₊ ≤ 2^k ↔ _
  rw [Nat.ceil_le,Nat.cast_pow,Nat.cast_ofNat,inv_eq_one_div,dyadic,div_le_iff₀ positive,
    div_le_iff₀ (by positivity : 0 < (2:ℚ)^k),mul_comm]

theorem dyadic_pos (k : ℕ) : 0 < dyadic k := by unfold dyadic; positivity

theorem twice_dyadic (k : ℕ) : 2*dyadic (k+1) = dyadic k := by
  unfold dyadic
  rw [pow_succ]
  field_simp
  ring

def value {S : ℕ} (i : Fin (S+2)) : ℚ := if i = 0 then 0 else dyadic (i.val-1)

def Accurate {S : ℕ} (p : ℚ) (i : Fin (S+2)) := value i ≤ p ∧ p ≤ 2*value i

/-- Out-of-range exponents are saturated to keep this encoder total. -/
def encode (S : ℕ) (p : ℚ) : Fin (S+2) :=
  if 0 < p then ⟨min (exponent p) S+1,by have := Nat.min_le_right (exponent p) S; omega⟩ else 0

theorem encode_nonzero (S : ℕ) (p : ℚ) : encode S p ≠ 0 ↔ 0 < p := by
  by_cases h : 0 < p
  · have nz : (encode S p).val ≠ 0 := by simp [encode,h]
    exact ⟨fun _ => h,fun _ eq => nz (congrArg Fin.val eq)⟩
  · simp [encode,h]

theorem positive_value (S : ℕ) (p : ℚ) (small : dyadic S ≤ p) : value (encode S p) = dyadic (exponent p) := by
  have pos := (dyadic_pos S).trans_le small
  have bound := (exponent_le p pos S).mpr small
  rw [value,if_neg ((encode_nonzero S p).mpr pos)]
  simp [encode,pos,Nat.min_eq_left bound]

theorem accurate (S : ℕ) (p : ℚ) (valid : Admissible S p) : Accurate p (encode S p) := by
  rcases valid with rfl|⟨small,one⟩
  · simp [Accurate,encode,value]
  have pos := (dyadic_pos S).trans_le small
  unfold Accurate
  rw [positive_value S p small]
  refine ⟨(exponent_le p pos _).mp le_rfl,?_⟩
  cases h : exponent p with
  | zero => simp only [dyadic,pow_zero,div_one,mul_one]; linarith only [one]
  | succ k =>
    rw [twice_dyadic]
    exact (lt_of_not_ge (fun upper => by have := (exponent_le p pos k).mpr upper; omega)).le

theorem any_nonzero {S : ℕ} {p : ℚ} {i : Fin (S+2)} (good : Accurate p i) : i ≠ 0 ↔ 0 < p := by
  constructor
  · intro nz
    have pos : 0 < value i := by simpa [value,nz] using dyadic_pos (i.val-1)
    exact pos.trans_le good.1
  · intro pos eq
    have bound := good.2
    simp [eq,value] at bound
    exact (not_lt_of_ge bound) pos

def width (S : ℕ) := 1+(S+1).log2

theorem fits (S : ℕ) : S+2 ≤ 2^(width S) := by
  rw [width,Nat.add_comm 1 ((S+1).log2)]
  exact Nat.lt_log2_self (n := S+1)

theorem full_alphabet (S : ℕ) : 2^(width S-1) < S+2 := by
  have h := Nat.log2_self_le (n := S+1) (by omega)
  rw [show width S-1 = (S+1).log2 by unfold width; omega]
  omega

def pack {S w : ℕ} (bound : S+2 ≤ 2^w) (i : Fin (S+2)) : BitVec w :=
  BitVec.ofFin (i.castLE bound)

theorem pack_val {S w : ℕ} (bound : S+2 ≤ 2^w) (i : Fin (S+2)) : (pack bound i).toNat = i.val := rfl

theorem pack_zero {S w : ℕ} (bound : S+2 ≤ 2^w) (i : Fin (S+2)) : pack bound i = 0 ↔ i = 0 := by
  constructor
  · intro h
    apply Fin.ext
    have num := congrArg BitVec.toNat h
    simpa [pack_val] using num
  · rintro rfl
    rfl

def binary {S : ℕ} (i : Fin (S+2)) : BitVec (width S) := pack (fits S) i

theorem record_admissible (F : Formula d) : Admissible (sites F) (record F) := by
  by_cases yes : ∃ x, Better F x
  · exact .inr ⟨VerifierReadoutPrecision.spin_gap F yes,(VerifierReadoutPrecision.interval F).2⟩
  · exact .inl (VerifierReadoutPrecision.record_zero F yes)

def recordCode (F : Formula d) := encode (sites F) (record F)

theorem record_accurate (F : Formula d) : Accurate (record F) (recordCode F) := accurate _ _ (record_admissible _)

/-- This holds for every meter obeying the factor-two specification. -/
theorem record_verdict (F : Formula d) (c : Fin (sites F+2)) (h : Accurate (record F) c) :
    c ≠ 0 ↔ threshold F < record F := by
  rw [any_nonzero h]
  have tpos : 0 < threshold F := by unfold threshold; positivity
  constructor
  · intro pos
    have yes : ∃ x, Better F x := by
      by_contra no
      rw [VerifierReadoutPrecision.record_zero F no] at pos
      exact lt_irrefl _ pos
    exact (VerifierReadoutPrecision.noisy_threshold F _ (by simpa using tpos)).mpr yes
  · exact tpos.trans

abbrev rawFormula (V : Machine) (w t : Polynomial ℕ) (x : Word) :=
  ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)

abbrev Meter (V : Machine) (w t : Polynomial ℕ) :=
  (x : Word) → Fin (sites (rawFormula V w t x)+2)

def verdict {V : Machine} {w t : Polynomial ℕ} (read : Meter V w t) : Language := fun x => decide (read x ≠ 0)

theorem raw_decision (V : Machine) (w t : Polynomial ℕ) (read : Meter V w t)
    (valid : ∀ x, Accurate (record (rawFormula V w t x)) (read x)) :
    verdict read = VerifierReadoutPrecision.language V w t := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [verdict,VerifierReadoutPrecision.language,decide_eq_true_eq]
  exact record_verdict _ _ (valid x)

theorem p_equals_np_of_relative (meters : ∀ (V : Machine) (w t : Polynomial ℕ),
    (∀ x,Thermal.TotalAt V x (w.eval x.length) (t.eval x.length)) →
    ∃ read : Meter V w t, (∀ x, Accurate (record (rawFormula V w t x)) (read x)) ∧ InP (verdict read)) :
    PEqualsNP := by
  apply VerifierReadoutPrecision.p_equals_np_iff_readout.mpr
  intro V w t total
  obtain ⟨read,good,fast⟩ := meters V w t total
  rwa [← raw_decision V w t read good]

end PhysicalPnp.RelativeProbabilityCode
