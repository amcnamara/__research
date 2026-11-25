import PhysicalPnp.WiringGroundReadout

/-! The same decision threshold holds in a finite device with two storage
bits per station. Its energy excess exactly counts wires outside {0,1}. -/
namespace PhysicalPnp.WiringIntegerGround.FiniteDevice

open SharingCircle (Order word)
open WiringNinePhase (Affine)
open WiringSingleRail (FourLevels)
open private bits from PhysicalPnp.WiringIntegerGround

def level (a : Fin 4) : ℤ := (a.val:ℤ)-1
def values (s : Fin n → Fin 4) (i : Fin n) := level (s i)

theorem storage (n : ℕ) : Fintype.card (Fin n → Fin 4)=2^(2*n) := by simp [pow_mul]

def pack (x : Fin n → ℤ) (h : FourLevels x) (i : Fin n) : Fin 4 :=
  ⟨(x i+1).toNat,by have both := h i; omega⟩

theorem unpack (x : Fin n → ℤ) (h : FourLevels x) : values (pack x h)=x := by
  funext i
  have both := h i
  change (((x i+1).toNat:ℤ)-1)=x i
  omega

def allowed (e p : Order n) : Finset (Fin n → Fin 4) :=
  Finset.univ.filter fun s => ∀i, values s i+values s (e i)+values s (p i)=1

@[simp] theorem allowed_iff (e p : Order n) (s : Fin n → Fin 4) :
    s∈allowed e p ↔ Affine ℤ e p (values s) := by simp [allowed,Affine]

def badWires (s : Fin n → Fin 4) : ℕ := (Finset.univ.filter (fun i => s i=0 ∨ s i=3)).card

theorem defect_count (s : Fin n → Fin 4) : excess (values s)=2*(badWires s:ℤ) := by
  have atSite : ∀a : Fin 4, level a*(level a-1)=if a=0 ∨ a=3 then (2:ℤ) else 0 := by decide
  unfold excess values
  simp_rw [atSite]
  simp [badWires,Finset.sum_ite,mul_comm]

theorem energy_count (e p : Order n) (s : Fin n → Fin 4) (ok : s∈allowed e p) :
    3*energy (values s)=(n:ℤ)+6*(badWires s:ℤ) := by
  rw [identity e p (values s) ((allowed_iff ..).mp ok),defect_count]
  ring

private def energies (e p : Order n) := (allowed e p).image (fun s => (energy (values s)).toNat)
private theorem offered (e p : Order n) {x : Fin n → ℤ} (ok : Affine ℤ e p x) (h : FourLevels x) :
    (energy x).toNat∈energies e p := by
  refine Finset.mem_image.mpr ⟨pack x h,(allowed_iff ..).mpr (by simpa only [unpack] using ok),?_⟩
  rw [unpack]

/-- A finite exhaustive reference evaluator. The physical question is the
cost of obtaining the indicated minimum from the installed wiring. -/
def minimum (e p : Order n) {r : Fin n → ℤ} (ok : Affine ℤ e p r) (range_ : FourLevels r) : ℕ :=
  (energies e p).min' ⟨_,offered e p ok range_⟩

theorem installed (e p : Order n) {r : Fin n → ℤ} (ok : Affine ℤ e p r) (range_ : FourLevels r) :
    ∃ s∈allowed e p, energy (values s)=(minimum e p ok range_:ℤ) := by
  obtain ⟨s,mem,hit⟩ := Finset.mem_image.mp ((energies e p).min'_mem ⟨_,offered e p ok range_⟩)
  have ge : 0≤energy (values s) := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  exact ⟨s,mem,by simpa only [Int.toNat_of_nonneg ge] using congrArg (fun m : ℕ => (m:ℤ)) hit⟩

theorem minimum_gap (e p : Order n) {r : Fin n → ℤ} (ok : Affine ℤ e p r) (range_ : FourLevels r) :
    (HistoryCNF.BinarySAT (word e p) → 3*(minimum e p ok range_:ℤ)=n) ∧
    (¬HistoryCNF.BinarySAT (word e p) → (n:ℤ)+6≤3*(minimum e p ok range_:ℤ)) := by
  obtain ⟨s,mem,reached⟩ := installed e p ok range_
  have feasible := (allowed_iff ..).mp mem
  constructor
  · intro yes
    obtain ⟨a,aok⟩ := (SharingCircle.word_iff ..).mp yes
    have bitRange : FourLevels (bits a) := fun i => by cases v : a i <;> simp [bits,v]
    obtain ⟨works,lev⟩ := boolean_energy e p a aok
    have high := Finset.min'_le (energies e p) _ (offered e p works bitRange)
    change minimum e p ok range_≤_ at high
    have nonnegative : 0≤energy (bits a) := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have highZ := Int.ofNat_le.mpr high
    rw [Int.toNat_of_nonneg nonnegative] at highZ
    linarith [lower e p _ feasible]
  · intro no
    simpa only [←reached] using gap e p no _ feasible

end PhysicalPnp.WiringIntegerGround.FiniteDevice
