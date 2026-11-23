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

instance {S : ℕ} (p : ℚ) (i : Fin (S+2)) : Decidable (Accurate p i) := by unfold Accurate; infer_instance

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

private theorem decreasing : StrictAnti dyadic := fun _ _ h =>
  one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num : (1:ℚ)<2) h)

private def fraction (S : ℕ) (i : Fin S) : ℚ := 1 - (i.val:ℚ)/(2*((S:ℚ)+1))
private def sample (S : ℕ) (i : Fin S) := fraction S i * dyadic i.val

private theorem fraction_range (i : Fin S) : 1/2 ≤ fraction S i ∧ fraction S i ≤ 1 := by
  have bound : (i.val:ℚ) ≤ S := by exact_mod_cast i.isLt.le
  have pos : (0:ℚ) < 2*((S:ℚ)+1) := by positivity
  have half : (i.val:ℚ)/(2*((S:ℚ)+1)) ≤ 1/2 := (div_le_iff₀ pos).mpr (by linarith only [bound])
  have nonneg := div_nonneg (Nat.cast_nonneg (α := ℚ) i.val) pos.le
  unfold fraction
  constructor <;> linarith only [half,nonneg]

private theorem sample_valid (i : Fin S) : Admissible S (sample S i) := by
  have range := fraction_range i
  refine .inr ⟨?_,?_⟩
  · calc
      dyadic S ≤ dyadic (i.val+1) := decreasing.antitone i.isLt
      _ = (1/2:ℚ)*dyadic i.val := by linarith only [twice_dyadic i.val]
      _ ≤ _ := mul_le_mul_of_nonneg_right range.1 (dyadic_pos _).le
  · have hi : dyadic i.val ≤ 1 := by simpa [dyadic] using decreasing.antitone (Nat.zero_le i.val)
    exact (mul_le_of_le_one_left (dyadic_pos i.val).le range.2).trans hi

private theorem sample_pos (i : Fin S) : 0 < sample S i :=
  mul_pos (lt_of_lt_of_le (by norm_num : (0:ℚ)<1/2) (fraction_range i).1) (dyadic_pos _)

private theorem separate (i j : Fin S) (h : i < j) : 2*sample S j < sample S i := by
  have smaller : fraction S j < fraction S i := by
    apply sub_lt_sub_left
    exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (by exact_mod_cast h)
  have shift : 2*dyadic j.val ≤ dyadic i.val := calc
    _ ≤ 2*dyadic (i.val+1) := mul_le_mul_of_nonneg_left (decreasing.antitone h) (by norm_num)
    _ = _ := twice_dyadic _
  unfold sample
  calc
    _ = fraction S j * (2*dyadic j.val) := by ring
    _ ≤ fraction S j * dyadic i.val := mul_le_mul_of_nonneg_left shift (by linarith only [(fraction_range j).1])
    _ < _ := mul_lt_mul_of_pos_right smaller (dyadic_pos _)

/-- On the whole promised rational interval, zero and `S` mutually
twofold-separated positive targets require distinct reports. -/
theorem alphabet_lower {A : Type*} [Fintype A] (S : ℕ) (read : ℚ → A) (level : A → ℚ)
    (valid : ∀ p, Admissible S p → level (read p) ≤ p ∧ p ≤ 2*level (read p)) : S+1 ≤ Fintype.card A := by
  let send : Option (Fin S) → A := fun t => t.elim (read 0) (fun i => read (sample S i))
  have zero := valid 0 (.inl rfl)
  have nz (i : Fin S) : read 0 ≠ read (sample S i) := by
    intro h
    have good := valid _ (sample_valid i)
    rw [← h] at good
    linarith only [zero.1,good.2,sample_pos i]
  have neq (i j : Fin S) (h : i < j) : read (sample S i) ≠ read (sample S j) := by
    intro same
    have hi := (valid _ (sample_valid i)).2
    have hj := (valid _ (sample_valid j)).1
    rw [same] at hi
    linarith only [hi,hj,separate i j h]
  have inj : Function.Injective send := by
    rintro ( _ | i) ( _ | j) h
    · rfl
    · exact (nz j h).elim
    · exact (nz i h.symm).elim
    · rcases lt_trichotomy i j with small|same|large
      · exact (neq _ _ small h).elim
      · exact congrArg some same
      · exact (neq _ _ large h.symm).elim
  simpa using Fintype.card_le_of_injective send inj

/-- Closed factor-two intervals allow the endpoint `p=1` to share the
report for `1/2`. The alphabet then has precisely `S+1` symbols for `S>0`. -/
def compact (S : ℕ) (nonempty : 0 < S) (p : ℚ) : Fin (S+1) :=
  if 0 < p then ⟨max 1 (min (exponent p) S), Nat.lt_succ_of_le (max_le nonempty (Nat.min_le_right _ _))⟩ else 0

def compactValue {S : ℕ} (c : Fin (S+1)) : ℚ := if c = 0 then 0 else dyadic c.val

theorem compact_accurate (S : ℕ) (nonempty : 0 < S) (p : ℚ) (valid : Admissible S p) :
    compactValue (compact S nonempty p) ≤ p ∧ p ≤ 2*compactValue (compact S nonempty p) := by
  rcases valid with rfl|⟨small,cap⟩
  · simp [compactValue,compact]
  have pos := (dyadic_pos S).trans_le small
  have room := (exponent_le p pos S).mpr small
  have live : compact S nonempty p ≠ 0 := by
    intro eq
    have val := congrArg Fin.val eq
    simp [compact,pos] at val
  rw [compactValue,if_neg live]
  change dyadic (compact S nonempty p).val ≤ p ∧ p ≤ 2*dyadic (compact S nonempty p).val
  simp only [compact,if_pos pos,Nat.min_eq_left room]
  have good := accurate S p (.inr ⟨small,cap⟩)
  unfold Accurate at good
  rw [positive_value S p small] at good
  cases e : exponent p with
  | zero =>
    have atOne : 1 ≤ p := by simpa [e,dyadic] using good.1
    have one : p = 1 := le_antisymm cap atOne
    norm_num [dyadic,one]
  | succ k => simpa only [max_eq_right (by omega : 1 ≤ k+1),e] using good

end PhysicalPnp.RelativeProbabilityCode
