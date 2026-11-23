import PhysicalPnp.HotSampling
import PhysicalPnp.ParityComposition
import Mathlib.Data.ZMod.Basic

/-! Recover a ground-sector count from the exact rational occupation of one
reference spin. Excited-state multiplicities in both spin sectors may be unknown. -/

namespace PhysicalPnp.ReferenceReadout

open HotReadout Std.Sat ParityComposition

variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

/-- The probability that a Gibbs sample has its distinguished spin switched on. -/
def occupancy (off : A → ℕ) (on : B → ℕ) (z : ℚ) :=
  Gibbs.partition on z / (Gibbs.partition off z + Gibbs.partition on z)

def odds (u : ℚ) := u / (1-u)

theorem occupancy_odds (off : A → ℕ) (on : B → ℕ) {z : ℚ} (pos : 0<z) :
    odds (occupancy off on z) = Gibbs.partition on z / Gibbs.partition off z := by
  have p := Gibbs.partition_pos off pos
  have t := Gibbs.partition_pos on pos
  have s := add_pos p t
  unfold odds occupancy
  rw [show 1-Gibbs.partition on z/(Gibbs.partition off z+Gibbs.partition on z) =
      Gibbs.partition off z/(Gibbs.partition off z+Gibbs.partition on z) by
    field_simp]
  exact div_div_div_cancel_right₀ s.ne' _ _

/-- Use the extended-Euclidean modular inverse of the reduced rational denominator. -/
def decode (m : ℕ) (r : ℚ) : ℕ :=
  ((r.num : ZMod m) * (r.den : ZMod m)⁻¹).val

theorem decode_ratio {N D m c : ℕ} (pos : 0<D) (den_one : D ≡ 1 [MOD m])
    (num_c : N ≡ c [MOD m]) {r : ℚ} (value : r = (N:ℚ)/D) : decode m r = c % m := by
  have rational : r = Rat.divInt N D := by simpa only [Rat.divInt_eq_div,Int.cast_natCast] using value
  have divisor : r.den ∣ D := by
    apply Int.natCast_dvd_natCast.mp
    rw [rational]
    exact Rat.den_dvd _ _
  have cop : D.Coprime m := den_one.gcd_eq.trans (Nat.gcd_one_left m)
  have unit := (ZMod.isUnit_iff_coprime r.den m).mpr (cop.of_dvd_left divisor)
  have eqQ := (div_eq_div_iff (by exact_mod_cast r.den_nz : (r.den:ℚ) ≠ 0)
    (by exact_mod_cast pos.ne' : (D:ℚ) ≠ 0)).mp (r.num_div_den.trans value)
  have eqI : r.num * (D:ℤ) = (N:ℤ)*r.den := by exact_mod_cast eqQ
  have cross := congrArg (fun x : ℤ => (x : ZMod m)) eqI
  push_cast at cross
  have zd : (D : ZMod m) = 1 := by simpa using (ZMod.natCast_eq_natCast_iff D 1 m).mpr den_one
  have zn := (ZMod.natCast_eq_natCast_iff N c m).mpr num_c
  rw [zd,mul_one,zn] at cross
  rw [decode,cross,mul_assoc,ZMod.mul_inv_of_unit _ unit,mul_one,ZMod.val_natCast]

/-- A unique reference ground state makes the denominator invertible even after
rational reduction and even when q−1 is composite. No excited counts are inputs to decode. -/
theorem read_sectors (off : A → ℕ) (on : B → ℕ) {C q : ℕ} (hq : 1<q)
    (bo : ∀ a, off a ≤ C) (bi : ∀ a, on a ≤ C) (reference : Fintype.card {a // off a=0} = 1) :
    decode (q-1) (odds (occupancy off on (fugacity q))) = Fintype.card {a // on a=0} % (q-1) := by
  have positive : 0<fugacity q := by
    unfold fugacity
    exact div_pos (by exact_mod_cast (show 0<q-1 by omega)) (by exact_mod_cast (show 0<q by omega))
  have qi := Nat.zero_lt_of_lt hq
  have qrat : (0:ℚ)<q := by exact_mod_cast qi
  have pZ := Gibbs.partition_pos off positive
  have pnum : 0<(numerator off C q : ℚ) := by rw [numerator_eq off bo qi]; positivity
  have r0 := ground_residue off C qi
  rw [reference] at r0
  apply decode_ratio (by exact_mod_cast pnum) r0 (ground_residue on C qi)
  rw [occupancy_odds off on positive, numerator_eq on bi qi, numerator_eq off bo qi]
  exact (mul_div_mul_right _ _ (pow_pos qrat C).ne').symm

/-- Sector size bounds keep the measured spin population away from zero and one. -/
theorem occupancy_band (off : A → ℕ) (on : B → ℕ) {C : ℕ}
    (bo : ∀ a, off a ≤ C) (bi : ∀ a, on a ≤ C) (size : Fintype.card A = Fintype.card B)
    (w k : ℕ) : occupancy off on (fugacity (radix w k C)) ∈ Set.Icc (1/3:ℚ) (2/3) := by
  let q := radix w k C
  obtain ⟨ol,oh⟩ := HotSampling.partition_band off bo w k
  obtain ⟨il,ih⟩ := HotSampling.partition_band on bi w k
  rw [← size] at il ih
  have npos : (0:ℚ)<Fintype.card A := by exact_mod_cast Fintype.card_pos
  have total : 0<Gibbs.partition off (fugacity q)+Gibbs.partition on (fugacity q) := by dsimp only [q]; linarith
  change 1/3 ≤ occupancy off on (fugacity q) ∧ occupancy off on (fugacity q) ≤ 2/3
  rw [occupancy,le_div_iff₀ total,div_le_iff₀ total]
  constructor <;> linarith

/-- A short CNF construction with an inactive reference state and one active state per source model. -/
def sector (p : Packet) (b : Bool) (a : Fin p.arity → Bool) :=
  violations (optional p).formula (Fin.snoc a b)

theorem sector_zero (p : Packet) (b : Bool) (a : Fin p.arity → Bool) :
    sector p b a = 0 ↔ if b then p.formula.eval a = true else a = (fun _ => false) := by
  rw [sector, violations_zero,optional_spec]
  cases b <;> simp [Fin.snoc_comp_castSucc, funext_iff]

theorem off_one (p : Packet) : Fintype.card {a // sector p false a = 0} = 1 := by
  let zero : Fin p.arity → Bool := fun _ => false
  have eq (a) : sector p false a=0 ↔ a=zero := by simpa [zero] using sector_zero p false a
  rw [Fintype.card_congr (Equiv.subtypeEquivRight eq)]
  simp

theorem on_count (p : Packet) : Fintype.card {a // sector p true a = 0} = count p :=
  Fintype.card_congr (Equiv.subtypeEquivRight (fun a => by simpa using sector_zero p true a))

/-- Only the exact population of the switch enters the readout, apart from the known modulus. -/
def read (p : Packet) (w k : ℕ) :=
  let q := radix w k (optional p).formula.length
  decode (q-1) (odds (occupancy (sector p false) (sector p true) (fugacity q)))

theorem read_count (p : Packet) (w k : ℕ) :
    read p w k = count p % (radix w k (optional p).formula.length-1) := by
  have hq : 1<radix w k (optional p).formula.length := by
    unfold radix; apply one_lt_pow₀ (by decide); unfold bits; omega
  rw [read, read_sectors (sector p false) (sector p true) hq (fun a => violations_le _ _) (fun a => violations_le _ _) (off_one p),
    on_count]

def packet (V : Machine) (x : Word) (s t : ℕ) : Packet := ⟨_,ParsimoniousCNF.verifierCNF V x s t⟩

theorem verifier_count (V : Machine) (x : Word) (s t k : ℕ) (total : Thermal.TotalAt V x s t) :
    read (packet V x s t) s k = Fintype.card (Thermal.AcceptingCertificates V x s t) := by
  rw [read_count]
  have cnt : count (packet V x s t) = Fintype.card (Thermal.AcceptingCertificates V x s t) :=
    ParsimoniousCNF.model_count _ _ _ _ total
  rw [cnt,Nat.mod_eq_of_lt]
  have le := Fintype.card_subtype_le
    (fun c : Thermal.Certificate s => (V.run (V.initial x (Thermal.word c)) t).control = .halt true)
  have size := Thermal.certificate_count s
  have large := radix_large s k (optional (packet V x s t)).formula.length
  change Fintype.card (Thermal.AcceptingCertificates V x s t) ≤ _ at le
  omega

def language (V : Machine) (s p : Polynomial ℕ) (k : ℕ) : Language := fun x =>
  decide (0 < read (packet V x (s.eval x.length) (p.eval x.length)) (s.eval x.length) k)

theorem p_equals_np_iff_reference (k : ℕ) :
    PEqualsNP ↔ ∀ (V : Machine) (s p : Polynomial ℕ),
      (∀ x, Thermal.TotalAt V x (s.eval x.length) (p.eval x.length)) → InP (language V s p k) := by
  have eq (V : Machine) (s p : Polynomial ℕ)
      (h : ∀ x, Thermal.TotalAt V x (s.eval x.length) (p.eval x.length)) :
      language V s p k = HotReadout.residueLanguage V s p k := by
    funext x
    simp only [language,HotReadout.residueLanguage,verifier_count V x _ _ k (h x),
      HotReadout.verifier_count V x _ _ k (h x)]
  rw [p_equals_np_iff_hot_residue k]
  exact ⟨fun solve V s p h => (eq V s p h).symm ▸ solve V s p h,
    fun solve V s p h => eq V s p h ▸ solve V s p h⟩

/-- Three formulas with identical arity, clause count and literal count. The
unsatisfiable reading lies strictly between two satisfiable readings. -/
def controls (i : Fin 3) : Packet :=
  let yes : CNF.Clause (Fin 1) := [(0,true),(0,true)]
  let no : CNF.Clause (Fin 1) := [(0,false),(0,false)]
  let taut : CNF.Clause (Fin 1) := [(0,true),(0,false)]
  ⟨1,if i=0 then [yes,yes,yes] else if i=1 then [yes,no,taut] else [taut,taut,taut]⟩

def controlPopulation (i : Fin 3) := occupancy (sector (controls i) false) (sector (controls i) true) (fugacity 16)

private theorem onePartition (E : (Fin 1 → Bool) → ℕ) (z : ℚ) :
    Gibbs.partition E z = z^E (fun _ => false)+z^E (fun _ => true) := by
  let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique _ _).symm
  rw [Gibbs.partition,← e.sum_comp (fun x => z^E x), Fintype.sum_bool]
  exact add_comm _ _

private theorem controlZ (i : Fin 3) (b : Bool) :
    Gibbs.partition (sector (controls i) b) (fugacity 16) =
      fugacity 16 ^ sector (controls i) b (fun _ => false) + fugacity 16 ^ sector (controls i) b (fun _ => true) :=
  onePartition (sector (controls i) b) _

private theorem controlEnergy (i : Fin 3) (b x : Bool) :
    sector (controls i) b (fun _ => x) =
      if b then (if i=0 then (if x then 0 else 3) else if i=1 then 1 else 0) else (if x then 1 else 0) := by
  fin_cases i <;> cases b <;> cases x <;> rfl

theorem control_values :
    (controlPopulation 0,controlPopulation 1,controlPopulation 2) = (241/497,30/61,32/63) ∧
    (decode 15 (odds (controlPopulation 0)),decode 15 (odds (controlPopulation 1)),
      decode 15 (odds (controlPopulation 2))) = (1,0,2) ∧
    controlPopulation 0 < controlPopulation 1 ∧ controlPopulation 1 < controlPopulation 2 := by
  have val (i : Fin 3) : controlPopulation i = if i=0 then 241/497 else if i=1 then 30/61 else 32/63 := by
    unfold controlPopulation occupancy
    simp only [controlZ,controlEnergy]
    fin_cases i <;> norm_num [fugacity]
  have v0 : controlPopulation 0=241/497 := by simpa using val 0
  have v1 : controlPopulation 1=30/61 := by simpa using val 1
  have v2 : controlPopulation 2=32/63 := by
    simpa [show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] using val 2
  rw [v0,v1,v2]
  have a : decode 15 ((241:ℚ)/256)=1 :=
    decode_ratio (N:=241) (D:=256) (c:=1) (by decide) (by decide) (by decide) rfl
  have b : decode 15 ((30:ℚ)/31)=0 :=
    decode_ratio (N:=30) (D:=31) (c:=0) (by decide) (by decide) (by decide) rfl
  have c : decode 15 ((32:ℚ)/31)=2 :=
    decode_ratio (N:=32) (D:=31) (c:=2) (by decide) (by decide) (by decide) rfl
  norm_num [odds] at a b c ⊢
  exact ⟨a,b,c⟩

end PhysicalPnp.ReferenceReadout
