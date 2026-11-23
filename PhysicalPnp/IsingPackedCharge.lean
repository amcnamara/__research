import PhysicalPnp.IsingFanoCharges
import PhysicalPnp.IsingFanoWitness
import Mathlib.Data.Nat.Size

/-! Replace several bounded homogeneous integer tests by one positional charge.
The bit bounds count coefficient magnitudes. An explicit sign costs one further bit.
The resulting rank-one inequality is an instance of the coefficient-specific gap
inequalities of [Laurent and Poljak](https://pure.uvt.nl/ws/portalfiles/portal/1216966/Gap.pdf). -/
namespace PhysicalPnp.IsingPackedCharge

open IsingParityWitness (signed)
open QuadraticPhase (sign)

variable {I : Type*}

/-- Least significant digit first, permitting negative coefficients. -/
def value (b : ℤ) : List ℤ → ℤ
  | [] => 0
  | a::rest => a+b*value b rest

/-- Pack any finite ordered list of coefficient rows into a single integer row. -/
def pack (b : ℤ) : List (I → ℤ) → I → ℤ
  | [], _ => 0
  | r::rest, i => r i+b*pack b rest i

theorem coordinate (b : ℤ) (rows : List (I → ℤ)) (i : I) :
    pack b rows i=value b (rows.map (fun r => r i)) := by
  induction rows with
  | nil => rfl
  | cons r rs ih => simp only [pack,List.map_cons,value,ih]

theorem linear [Fintype I] (b : ℤ) (rows : List (I → ℤ)) (v : I → ℤ) :
    (∑ i,pack b rows i*v i)=value b (rows.map fun r => ∑ i,r i*v i) := by
  induction rows with
  | nil => simp [pack,value]
  | cons r rows ih =>
    simp only [pack,List.map_cons,value,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum,ih]

theorem signed_pack [Fintype I] (b : ℤ) (rows : List (I → ℤ)) (x : I → Bool) :
    signed (pack b rows) x=value b (rows.map fun r => signed r x) :=
  linear b rows (fun i => sign (x i))

theorem value_of_zero (b : ℤ) (digits : List ℤ) (zero : ∀ a∈digits,a=0) : value b digits=0 := by
  induction digits with
  | nil => rfl
  | cons a ds ih =>
    simp [value,zero a (by simp),ih (fun d h => zero d (List.mem_cons_of_mem _ h))]

private theorem small_multiple (b z : ℤ) (hb : 0<b) (h : |b*z|<b) : z=0 := by
  by_contra ne
  have one : 1≤|z| := Int.add_one_le_iff.mpr (abs_pos.mpr ne)
  rw [abs_mul,abs_of_pos hb] at h
  have lower := mul_le_mul_of_nonneg_left one hb.le
  simpa using (lt_of_le_of_lt lower h)

/-- A bounded first digit of a zero value is zero modulo the base. Removing it
and repeating proves the simultaneous test. Full signed-digit uniqueness is unnecessary. -/
theorem value_zero_iff (b : ℤ) (hb : 0<b) (digits : List ℤ) (bound : ∀a∈digits,|a|<b) :
    value b digits=0 ↔ ∀a∈digits,a=0 := by
  refine ⟨?_,value_of_zero b digits⟩
  induction digits with
  | nil => simp
  | cons a ds ih =>
    intro zero
    have eq : b*value b ds= -a := by change a+b*value b ds=0 at zero; omega
    have small : |b*value b ds|<b := by simpa only [eq,abs_neg] using bound a (by simp)
    have tail := small_multiple b (value b ds) hb small
    have first : a=0 := by simpa [value,tail] using zero
    simpa only [List.forall_mem_cons] using
      And.intro first (ih (fun d h => bound d (List.mem_cons_of_mem _ h)) tail)

theorem signed_zero_iff [Fintype I] (b : ℤ) (hb : 0<b) (rows : List (I → ℤ)) (x : I → Bool)
    (bound : ∀r∈rows,|signed r x|<b) :
    signed (pack b rows) x=0 ↔ ∀r∈rows,signed r x=0 := by
  rw [signed_pack,value_zero_iff b hb _ (by simpa using bound)]
  simp

theorem signed_bound [Fintype I] (r : I → ℤ) (x : I → Bool) : |signed r x|≤∑ i,|r i| := by
  have unit (i) : |sign (x i)|=1 := by cases h : x i <;> simp [sign,h]
  simpa only [signed,abs_mul,unit,mul_one] using
    Finset.abs_sum_le_sum_abs (fun i => r i*sign (x i)) Finset.univ

theorem row_test [Fintype I] (b : ℤ) (hb : 0<b) (rows : List (I → ℤ))
    (bound : ∀r∈rows,(∑ i,|r i|)<b) (x : I → Bool) :
    signed (pack b rows) x=0 ↔ ∀r∈rows,signed r x=0 :=
  signed_zero_iff b hb rows x fun r h => (signed_bound r x).trans_lt (bound r h)

/-- When a packed value lies near zero, bounded digits allow only the first row
to contribute. This transports a sum-of-squares floor as well as nonvanishing. -/
theorem small_value_squares (b D : ℤ) (hb : 0<b) (hD : D<b) (ds : List ℤ)
    (bound : ∀a∈ds, |a|≤D) (h : |value b ds|<b-D) :
    (ds.map fun a => a^2).sum=(value b ds)^2 := by
  cases ds with
  | nil => simp [value]
  | cons a ds =>
    have low := bound a (by simp)
    have eq : b*value b ds = value b (a::ds)-a := by simp [value]
    have close : |b*value b ds|<b := by
      rw [eq]
      exact (abs_sub _ _).trans_lt (by omega)
    have vanish := small_multiple b (value b ds) hb close
    have digits := (value_zero_iff b hb ds (fun z hz => (bound z (List.mem_cons_of_mem _ hz)).trans_lt hD)).mp vanish
    have squares : (ds.map fun z => z^2).sum=0 := by
      apply List.sum_eq_zero
      intro p hp
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
      simp [digits z hz]
    simp [value,vanish,squares]

theorem magnitude (b : ℤ) (hb : 0<b) (ds : List ℤ) (bound : ∀a∈ds,|a|<b) :
    |value b ds|<b^ds.length := by
  induction ds with
  | nil => simp [value]
  | cons a ds ih =>
    have smaller := ih (fun z h => bound z (List.mem_cons_of_mem _ h))
    have cap : |value b ds|≤b^ds.length-1 := by omega
    have head := bound a (by simp)
    calc |value b (a::ds)| ≤ |a|+|b*value b ds| := abs_add_le _ _
      _ = |a|+b*|value b ds| := by rw [abs_mul,abs_of_pos hb]
      _ < b+b*(b^ds.length-1) := add_lt_add_of_lt_of_le head (mul_le_mul_of_nonneg_left cap hb.le)
      _ = b^(a::ds).length := by rw [List.length_cons,pow_succ]; ring

/-- At radix 2^k, a list of m rows with k-bit coefficient magnitudes packs
into at most k*m magnitude bits at each site, in addition to a sign bit. -/
theorem binary_size (k : ℕ) (rows : List (I → ℤ))
    (bound : ∀r∈rows, ∀i,|r i|<(2:ℤ)^k) (i : I) :
    (pack ((2:ℤ)^k) rows i).natAbs.size≤k*rows.length := by
  apply Nat.size_le.mpr
  have bound' := magnitude ((2:ℤ)^k) (by positivity) (rows.map fun r => r i)
    (by simpa using fun r hr => bound r hr i)
  rw [← coordinate,List.length_map,← pow_mul] at bound'
  apply Int.ofNat_lt.mp
  simpa only [Int.natCast_natAbs,Nat.cast_pow,Nat.cast_ofNat] using bound'

open IsingFano (Reading Point gram coeff)
open IsingFanoWitness (Test charge)

def order : Test ≃ Fin 28 := ((Equiv.refl IsingFano.Line).sumCongr finProdFinEquiv).trans finSumFinEquiv

def rows : List (Reading → ℤ) := List.ofFn fun i : Fin 28 => charge (order.symm i)

private theorem all_rows (p : (Reading → ℤ) → Prop) : (∀r∈rows,p r) ↔ ∀ w,p (charge w) := by
  simp only [rows,List.forall_mem_ofFn_iff]
  constructor
  · intro h w; simpa only [Equiv.symm_apply_apply] using h (order w)
  · intro h i; exact h _

/-- One weight per Fano reading. The least significant test is the first line test. -/
def fano : Reading → ℤ := pack 16 rows

/-- A finite check on 28 coefficient rows, independent of the 2^28 spin assignments. -/
theorem fano_row_norm : ∀ w : Test, (∑ i,|charge w i|)≤8 := by decide +kernel

theorem fano_residual (w : Test) (x : Reading → Bool) : |signed (charge w) x|≤8 :=
  (signed_bound _ _).trans (fano_row_norm w)

theorem fano_zero_iff (x : Reading → Bool) : signed fano x=0 ↔ ∀ w,signed (charge w) x=0 := by
  unfold fano
  rw [signed_zero_iff 16 (by decide) _ _ ((all_rows _).mpr fun w => (fano_residual w x).trans_lt (by decide))]
  exact all_rows _

theorem fano_nonzero (x : Reading → Bool) : signed fano x≠0 := fun h =>
  IsingFanoWitness.no_zero x ((fano_zero_iff x).mp h)

theorem fano_even_total : (∑ i,fano i)%2=0 := by decide +kernel

theorem fano_even_signed (x : Reading → Bool) : signed fano x%2=0 :=
  (IsingParityWitness.same_parity fano x).trans fano_even_total

/-- Nonvanishing and even parity alone already give a four-unit square floor. -/
theorem fano_parity_floor (x : Reading → Bool) : 4≤(signed fano x)^2 := by
  have even := fano_even_signed x
  have ne := fano_nonzero x
  have bound : (2:ℤ)≤|signed fano x| := by
    rcases le_or_gt 0 (signed fano x) with pos|neg
    · rw [abs_of_nonneg pos]; omega
    · rw [abs_of_neg neg]; omega
  simpa only [sq_abs] using pow_le_pow_left₀ (by decide : (0:ℤ)≤2) bound 2

private theorem row_squares (x : Reading → Bool) :
    ((rows.map (fun r => signed r x)).map (fun a => a^2)).sum=IsingFanoWitness.energy x := by
  simp only [rows,List.map_ofFn,List.sum_ofFn,Function.comp_apply,IsingFanoWitness.energy]
  exact order.symm.sum_comp (fun w : Test => (signed (charge w) x)^2)

/-- A coefficient-specific binary bound, stronger than the parity lower bound.
If the packed charge had absolute value below four, all higher residuals would
vanish and the single remaining square would violate the Fano floor of sixteen. -/
theorem fano_square_lower (x : Reading → Bool) : 16≤(signed fano x)^2 := by
  let ds := rows.map fun r => signed r x
  have packed : signed fano x=value 16 ds := signed_pack _ _ _
  by_cases near : |signed fano x|<8
  · have digits : ∀a∈ds, |a|≤8 := by
      simpa [ds] using (all_rows _).mpr (fun w => fano_residual w x)
    have floor := small_value_squares 16 8 (by decide) (by decide) ds digits (by simpa only [← packed] using near)
    rw [← packed] at floor
    exact (IsingFanoWitness.ground_lower x).trans_eq ((row_squares x).symm.trans floor)
  · have lower : (4:ℤ)≤|signed fano x| := by omega
    simpa only [sq_abs] using pow_le_pow_left₀ (by decide : (0:ℤ)≤4) lower 2

theorem fano_kernel (p : Point) : (∑ i,fano i*coeff i p)=0 := by
  rw [fano,linear]
  apply value_of_zero
  simpa using (all_rows _).mpr (fun w => IsingFanoWitness.projected_zero w p)

theorem fano_form_zero : IsingParityWitness.form fano (fun i j => (gram i j:ℝ))=0 := by
  have h := IsingFanoCharges.form_identity fano
  simp only [fano_kernel,Int.cast_zero,zero_pow (by decide : 2≠0),Finset.sum_const_zero] at h
  linarith

/-- For any normalized physical distribution, the same charge has mean square at least 16. -/
theorem fano_physical_form {S : Type*} [Fintype S] (p : S → ℝ) (obs : S → Reading → Bool)
    (positive : ∀ s, 0≤p s) (norm : ∑ s,p s=1) :
    16≤IsingParityWitness.form fano (IsingParityWitness.moment p obs) := by
  rw [IsingParityWitness.expectation]
  calc (16:ℝ) = ∑s,p s*16 := by rw [← Finset.sum_mul,norm,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
      (by exact_mod_cast fano_square_lower (obs s)) (positive s)

theorem fano_magnitude_bits (i : Reading) : (fano i).natAbs.size≤112 := by
  have small : ∀ (w : Test) (v : Reading),|charge w v|<(2:ℤ)^4 := by decide +kernel
  simpa [fano,rows] using binary_size 4 rows ((all_rows _).mpr small) i

/-- The largest magnitude in this particular numbering occupies exactly 109 bits. -/
theorem fano_max_bits :
    (∀ i,(fano i).natAbs.size≤109) ∧ ∃ i,(fano i).natAbs.size=109 := by
  have upper : ∀ i,(fano i).natAbs<2^109 := by decide +kernel
  have used : ∃ i,2^108≤(fano i).natAbs := by decide +kernel
  obtain ⟨i,hi⟩ := used
  exact ⟨fun v => Nat.size_le.mpr (upper v),i,le_antisymm (Nat.size_le.mpr (upper i)) (Nat.lt_size.mpr hi)⟩

end PhysicalPnp.IsingPackedCharge
