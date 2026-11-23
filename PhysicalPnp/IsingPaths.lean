import PhysicalPnp.DecoratedSampling
import PhysicalPnp.RationalReconstruction

/-! Replace each signed pair bond by an ordinary fixed-temperature path
between its two specified endpoints. Both endpoints may depend on the visible state. -/

namespace PhysicalPnp.IsingPaths

open ChainDecoration (Aux)

variable {I A B : Type*} [Fintype I]

abbrev Ends (I A : Type*) := A → I → Bool → Bool

def macroEnergy (ends : Ends I A) (a : A) :=
  ∑ i, HotChain.mismatch (ends a i false) (ends a i true)

def microEnergy (ends : Ends I A) (n : ℕ) (s : A × Aux I n) :=
  ∑ i, HotChain.energy n (ends s.1 i false) (ends s.1 i true) (s.2 i)

theorem micro_cap (ends : Ends I A) (n : ℕ) (s : A × Aux I n) :
    microEnergy ends n s ≤ (n+1)*Fintype.card I := by
  have bound := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => HotChain.energy_le n (ends s.1 i false) (ends s.1 i true) (s.2 i))
  simpa only [microEnergy,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.mul_comm] using bound

variable [DecidableEq I]

theorem hidden (ends : Ends I A) (n : ℕ) (a : A) :
    (∑ x : Aux I n, (1/2:ℚ)^microEnergy ends n (a,x)) =
      FixedBathWire.scale n ^ Fintype.card I * DecoratedSampling.effective n ^ macroEnergy ends a := by
  simp only [microEnergy,← Finset.prod_pow_eq_pow_sum]
  rw [← Fintype.prod_sum (fun (i : I) (x : HotChain.Spins n) =>
    (1/2:ℚ)^HotChain.energy n (ends a i false) (ends a i true) x)]
  change (∏ i, Gibbs.partition (HotChain.energy n (ends a i false) (ends a i true)) (1/2)) = _
  simp only [FixedBathWire.endpoints,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Finset.prod_pow_eq_pow_sum,macroEnergy,DecoratedSampling.effective]

/-- The visible distribution only depends on the energy above a shared baseline. -/
theorem partition [Fintype A] (ends : Ends I A) (n h : ℕ) (floor : ∀ a, h≤macroEnergy ends a) :
    Gibbs.partition (microEnergy ends n) (1/2) =
      (FixedBathWire.scale n ^ Fintype.card I * DecoratedSampling.effective n^h) *
      Gibbs.partition (fun a => macroEnergy ends a-h) (DecoratedSampling.effective n) := by
  unfold Gibbs.partition
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [hidden, mul_assoc,← pow_add,Nat.add_sub_of_le (floor a)]

theorem sectors [Fintype A] [Fintype B] (off : Ends I A) (on : Ends I B) (n h : ℕ)
    (lowerOff : ∀ a, h≤macroEnergy off a) (lowerOn : ∀ a, h≤macroEnergy on a) :
    ReferenceReadout.occupancy (microEnergy off n) (microEnergy on n) (1/2) =
      ReferenceReadout.occupancy (fun a => macroEnergy off a-h) (fun a => macroEnergy on a-h)
        (DecoratedSampling.effective n) := by
  rw [ReferenceReadout.occupancy,partition off n h lowerOff,partition on n h lowerOn,← mul_add]
  apply mul_div_mul_left
  exact (mul_pos (pow_pos (FixedBathWire.scale_pos n) _) (pow_pos (DecoratedSampling.effective_pos n) _)).ne'

variable [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

def population (off : Ends I A) (on : Ends I B) (n : ℕ) :=
  ReferenceReadout.occupancy (microEnergy off n) (microEnergy on n) (1/2)

def read (off : Ends I A) (on : Ends I B) (n : ℕ) :=
  ReferenceReadout.decode (FixedBathWire.radix n-1) (ReferenceReadout.odds (population off on n))

omit [DecidableEq I] [Nonempty A] in
private theorem floor_count (endpoints : Ends I A) (h : ℕ) (lower : ∀ a, h≤macroEnergy endpoints a) :
    Fintype.card {a // macroEnergy endpoints a-h=0} = Fintype.card {a // macroEnergy endpoints a=h} := by
  apply Fintype.card_congr (Equiv.subtypeEquivRight ?_)
  intro a
  have le := lower a
  omega

omit [DecidableEq I] [Fintype A] [Nonempty A] in
theorem macro_cap (endpoints : Ends I A) (a : A) : macroEnergy endpoints a ≤ Fintype.card I := by
  have h (i : I) : HotChain.mismatch (endpoints a i false) (endpoints a i true) ≤ 1 := by
    unfold HotChain.mismatch; split <;> decide
  simpa only [macroEnergy,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)

/-- The public floor cancels from the normalized reading in both sectors.
There can be extensive, unavoidable frustration even on yes instances. -/
theorem read_count (off : Ends I A) (on : Ends I B) (n h : ℕ)
    (lowerOff : ∀ a, h≤macroEnergy off a) (lowerOn : ∀ a, h≤macroEnergy on a)
    (one : Fintype.card {a // macroEnergy off a=h}=1) :
    read off on n = Fintype.card {a // macroEnergy on a=h} % (FixedBathWire.radix n-1) := by
  rw [read,population,sectors off on n h lowerOff lowerOn]
  change ReferenceReadout.decode _ (ReferenceReadout.odds (ReferenceReadout.occupancy
    (fun a => macroEnergy off a-h) (fun a => macroEnergy on a-h) (HotReadout.fugacity (FixedBathWire.radix n)))) = _
  rw [ReferenceReadout.read_sectors (fun a => macroEnergy off a-h) (fun a => macroEnergy on a-h)
    (C := Fintype.card I) (FixedBathWire.radix_gt n) (fun a => (Nat.sub_le _ _).trans (macro_cap off a))
    (fun a => (Nat.sub_le _ _).trans (macro_cap on a)) ((floor_count off h lowerOff).trans one),
    floor_count on h lowerOn]

def bits (width n edges : ℕ) := width+n*edges+(n+1)*edges

omit [Nonempty B] in
theorem denominator (off : Ends I A) (on : Ends I B) (n width : ℕ)
    (size : Fintype.card A+Fintype.card B ≤ 2^width) :
    (population off on n).den ≤ 2^bits width n (Fintype.card I) := by
  have fact := ReferencePrecision.denominator (microEnergy off n) (microEnergy on n) (by decide : 1<2)
    (micro_cap off n) (micro_cap on n)
  rw [show HotReadout.fugacity 2 = 1/2 by norm_num [HotReadout.fugacity]] at fact
  simp only [Fintype.card_prod,ChainDecoration.aux_count,← Nat.add_mul] at fact
  rw [bits,pow_add,pow_add]
  exact fact.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ size))

def readTicks (n L : ℕ) (ticks : ℤ) : Option ℕ :=
  let cap := 2^L
  (RationalReconstruction.decode cap (RationalReconstruction.dyadic ticks (RationalReconstruction.gridBits cap))).map
    (fun u => ReferenceReadout.decode (FixedBathWire.radix n-1) (ReferenceReadout.odds u))

theorem finite_read (off : Ends I A) (on : Ends I B) (n width : ℕ)
    (size : Fintype.card A+Fintype.card B ≤ 2^width) (ticks : ℤ) :
    let L := bits width n (Fintype.card I)
    let h := 2*L+3
    |population off on n-RationalReconstruction.dyadic ticks h| ≤ 1/(2:ℚ)^h →
    readTicks n L ticks = some (read off on n) := by
  dsimp only
  let u := population off on n
  let L := bits width n (Fintype.card I)
  have p := Gibbs.partition_pos (microEnergy off n) (by norm_num : 0<(1/2:ℚ))
  have q := Gibbs.partition_pos (microEnergy on n) (by norm_num : 0<(1/2:ℚ))
  have band : 0≤u ∧ u≤1 :=
    ⟨div_nonneg q.le (add_pos p q).le,(div_le_one (add_pos p q)).mpr (by linarith)⟩
  have places : RationalReconstruction.gridBits (2^L) = 2*L+3 := by
    rw [RationalReconstruction.gridBits,Nat.log2_two_pow]
    omega
  intro near
  change |u-RationalReconstruction.dyadic ticks (2*L+3)| ≤ 1/(2:ℚ)^(2*L+3) at near
  have exactReading := RationalReconstruction.decode_grid (K := 2^L) band.1 band.2
    (denominator off on n width size) ticks (by rwa [places])
  rw [readTicks,exactReading]
  rfl

end PhysicalPnp.IsingPaths
