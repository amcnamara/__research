import PhysicalPnp.ClauseParityFixedInput
import PhysicalPnp.PairShareDensityWeights
import PhysicalPnp.Gibbs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Sqrt

/-! A shared anchor register for width-three SAT. Site counts charge binary
records. Distinct terms may read the same anchor, at unrestricted distance. -/

namespace PhysicalPnp.PairShareBoard

open PairShareDensity (Anchor Mask Site Micro decode encode)
open Std.Sat (CNF)
open LocalReferenceSpin (Formula)

private theorem linear_fit (n : ℕ) : n ≤ (n+1).choose 2 := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right]
  omega

private theorem enough (n : ℕ) : ∃ k : ℕ, n ≤ k*(k-1)/2 :=
  ⟨n+1, by simpa only [Nat.choose_two_right] using linear_fit n⟩

/-- Search increasing register sizes, testing the integer triangular number. -/
def anchors (n : ℕ) : ℕ := Nat.find (enough n)

theorem fits (n : ℕ) : n ≤ (anchors n).choose 2 := by
  rw [Nat.choose_two_right]
  exact Nat.find_spec (enough n)

theorem least (n k : ℕ) : anchors n ≤ k ↔ n ≤ k.choose 2 := by
  constructor
  · intro h
    exact (fits n).trans (Nat.choose_le_choose 2 h)
  · intro h
    exact Nat.find_min' (enough n) (by simpa only [Nat.choose_two_right] using h)

theorem anchors_linear (n : ℕ) : anchors n ≤ n+1 := (least ..).mpr (linear_fit n)

theorem anchors_sqrt (n : ℕ) : anchors n ≤ (2*n).sqrt+2 := by
  apply (least ..).mpr
  rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  have h := Nat.lt_succ_sqrt (2*n)
  simp only [Nat.add_sub_cancel, Nat.succ_eq_add_one] at *
  have sub : (2*n).sqrt+2-1=(2*n).sqrt+1 := by omega
  rw [sub]
  nlinarith

theorem anchors_hundred : anchors 100=15 := by
  have lo := (least 100 14).not.mpr (by decide)
  have hi := (least 100 15).mpr (by decide)
  omega

/-- One data site together with the shared anchors that its bit uses. -/
def literalSites (m : Fin n → Mask k) (i : Fin n) : Finset (Fin k ⊕ Fin n) :=
  insert (.inr i) ((m i).map Function.Embedding.inl)

theorem literal_count (m : Fin n → Mask k) (i : Fin n) :
    (literalSites m i).card = (m i).card+1 := by
  simp [literalSites, Function.Embedding.inl]

/-- Distinct sites needed to evaluate one clause, charging repeated reads once. -/
def addresses (m : Fin n → Mask k) : CNF.Clause (Fin n) → Finset (Fin k ⊕ Fin n)
  | [] => ∅
  | l::rest => literalSites m l.1 ∪ addresses m rest

theorem width (m : Fin n → Mask k) (two : ∀ i, (m i).card=2) (c : CNF.Clause (Fin n)) :
    (addresses m c).card ≤ 3*c.length := by
  induction c with
  | nil => simp [addresses]
  | cons l c ih =>
    have h := Finset.card_union_le (literalSites m l.1) (addresses m c)
    rw [literal_count,two] at h
    simp only [addresses, List.length_cons]
    omega

private theorem parity_agrees (s : Mask k) (u v : Anchor k) (eq : ∀j∈s, u j=v j) :
    ClauseWalsh.parity s u=ClauseWalsh.parity s v := by
  unfold ClauseWalsh.parity
  rw [show s.filter (fun j => u j) = s.filter (fun j => v j) from
    Finset.filter_congr (fun j hj => by rw [eq j hj])]

theorem local_bit (m : Fin n → Mask k) (i : Fin n) (x y : Micro k n)
    (agree : ∀ p∈literalSites m i, x p=y p) : decode m x i=decode m y i := by
  unfold decode
  rw [agree (.inr i) (Finset.mem_insert_self ..)]
  congr 1
  exact parity_agrees _ _ _ (fun j hj => agree (.inl j) (by
    simp [literalSites, Function.Embedding.inl, hj]))

theorem local_term (m : Fin n → Mask k) (c : CNF.Clause (Fin n)) (x y : Micro k n)
    (agree : ∀ p∈addresses m c, x p=y p) : c.eval (decode m x)=c.eval (decode m y) := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    have h := local_bit m l.1 x y (fun p hp => agree p (Finset.mem_union_left _ hp))
    have t := ih (fun p hp => agree p (Finset.mem_union_right _ hp))
    simp only [CNF.Clause.eval, List.any_cons] at t ⊢
    rw [h,t]

def energy (m : Fin n → Mask k) (F : Formula n) (x : Micro k n) : ℕ :=
  HotReadout.violations F (decode m x)

theorem terms (m : Fin n → Mask k) (F : Formula n) (x : Micro k n) :
    energy m F x=(F.map fun c => if c.eval (decode m x) then 0 else 1).sum := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    cases eq : c.eval (decode m x) <;> simp [energy, HotReadout.violations, eq] at ih ⊢ <;> omega

theorem logical_iff (m : Fin n → Mask k) (F : Formula n) :
    (∃ v, F.eval v=true) ↔ ∃ x, energy m F x=0 := by
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨encode m v (fun _ => false), by simpa [energy, HotReadout.violations_zero] using hv⟩
  · rintro ⟨x,hx⟩
    exact ⟨decode m x, (HotReadout.violations_zero ..).mp hx⟩

/-- A zero-energy record consists of a satisfying assignment and freely chosen anchors. -/
def models (m : Fin n → Mask k) (F : Formula n) :
    {x : Micro k n // energy m F x=0} ≃ ParsimoniousCNF.Models F × Anchor k where
  toFun x := (⟨decode m x.val, (HotReadout.violations_zero ..).mp x.property⟩,
    PairShareDensity.anchors x.val)
  invFun p := ⟨encode m p.1.val p.2, by simpa [energy, HotReadout.violations_zero] using p.1.property⟩
  left_inv x := Subtype.ext (PairShareDensity.reconstruct m x.val)
  right_inv p := Prod.ext (Subtype.ext (PairShareDensity.decode_encode ..)) (PairShareDensity.anchors_encode ..)

theorem model_count (m : Fin n → Mask k) (F : Formula n) :
    Fintype.card {x : Micro k n // energy m F x=0}=2^k*Fintype.card (ParsimoniousCNF.Models F) := by
  rw [Fintype.card_congr (models m F)]
  simp [Fintype.card_fun, Nat.mul_comm]

def masks (n : ℕ) : Fin n → Mask (anchors n) := PairShareDensity.layout (fits n)

theorem anchor_requirement (n k : ℕ) :
    (∃ m : Fin n → Mask k, (∀i, (m i).card≤2) ∧
      ∀v, PairShareDensity.Flat (PairShareDensity.supports m) (PairShareDensity.offsets v)) ↔
    anchors n ≤ k := (PairShareDensity.feasible_iff k n).trans (least n k).symm

theorem raw (w : Word) : HistoryCNF.BinarySAT w ↔
    ∃ x, energy (masks (ClauseParityFixedInput.spinCount w.length)) (ClauseParityFixedInput.board w) x=0 :=
  (ClauseParityFixedInput.sat_iff w).trans (logical_iff ..)

/-- On parsed inputs the only multiplicity added to the dense original model set
is the number of anchor strings. Invalid files are covered by `raw`. -/
def rawModels (w : Word) (p : SpectralRawFormula.Packed) (ok : SpectralRawFormula.parse w=some p) :
    let n := ClauseParityFixedInput.spinCount w.length
    {x : Micro (anchors n) n // energy (masks n) (ClauseParityFixedInput.board w) x=0} ≃
      ParsimoniousCNF.Models p.formula × Anchor (anchors n) :=
  (models ..).trans ((ClauseParityFixedInput.models w p ok).prodCongr (Equiv.refl _))

/-- One independently addressable spin per unit storage cell. Clause interactions
can span arbitrarily many columns of this strip. -/
def storageStrip (k n : ℕ) : Site k n ≃ Fin 1 × Fin (k+n) :=
  finSumFinEquiv.trans (Equiv.uniqueProd (Fin (k+n)) (Fin 1)).symm

theorem resources (w : Word) :
    let n := ClauseParityFixedInput.spinCount w.length
    Fintype.card (Site (anchors n) n)=n+anchors n ∧
    Fintype.card (Site (anchors n) n)≤4*(w.length+1)+1 ∧
    (ClauseParityFixedInput.board w).length=18*(w.length+1) ∧
    ∀ c∈ClauseParityFixedInput.board w, (addresses (masks n) c).card≤9 := by
  dsimp only
  have count (n : ℕ) : Fintype.card (Site (anchors n) n)=n+anchors n := by
    simp [Site, Nat.add_comm]
  refine ⟨count _, ?_, ClauseParityFixedInput.board_length w, ?_⟩
  · rw [count]
    have bound := anchors_linear (ClauseParityFixedInput.spinCount w.length)
    unfold ClauseParityFixedInput.spinCount at *
    omega
  · intro c hc
    exact (width _ (PairShareDensity.layout_card _) c).trans
      (Nat.mul_le_mul_left 3 (ClauseParityFixedInput.board_width w c hc))

theorem partition (m : Fin n → Mask k) (F : Formula n) (q : ℚ) :
    Gibbs.partition (energy m F) q=2^k * Gibbs.partition (HotReadout.violations F) q :=
  PairShareDensity.partition m (fun v => q^HotReadout.violations F v)

/-- Measure two named spins of a single draw from the full board. -/
def pairRead (m : Fin n → Mask k) (F : Formula n) (q : ℚ) (i j : Site k n) (a b : Bool) : ℚ :=
  PairGroundIdentifiability.jointMass (fun x => q^energy m F x) i j a b / Gibbs.partition (energy m F) q

/-- Also applies at zero fugacity when at least one zero-energy configuration exists. -/
theorem pair_of_positive_partition (m : Fin n → Mask k) (two : ∀i, (m i).card=2)
    (unique : Function.Injective m) (F : Formula n) (q : ℚ) (pos : 0<Gibbs.partition (energy m F) q)
    (i j : Site k n) (a b : Bool) :
    pairRead m F q i j a b=if i=j then (if a=b then 1/2 else 0) else 1/4 := by
  let v : Fin n → Bool := fun _ => false
  have flat := (PairShareDensity.local_iff m (fun i => (two i).le) v).mpr ⟨two, unique⟩
  exact PairShareDensity.probability m ((PairShareDensity.flat_data_iff m v).mp flat)
    (fun y => q^HotReadout.violations F y) pos i j a b

theorem warm_pair (m : Fin n → Mask k) (two : ∀i, (m i).card=2) (unique : Function.Injective m)
    (F : Formula n) (q : ℚ) (positive : 0<q) (i j : Site k n) (a b : Bool) :
    pairRead m F q i j a b=if i=j then (if a=b then 1/2 else 0) else 1/4 :=
  pair_of_positive_partition m two unique F q (Gibbs.partition_pos _ positive) i j a b

/-- The parity read on one addressed triple retains the original logical-bit probability. -/
theorem logical_ratio (m : Fin n → Mask k) (F : Formula n) (q : ℚ) (i : Fin n) (b : Bool) :
    (∑ x : Micro k n, if decode m x i=b then q^energy m F x else 0) / Gibbs.partition (energy m F) q =
    (∑ v, if v i=b then q^HotReadout.violations F v else 0) / Gibbs.partition (HotReadout.violations F) q := by
  have num := PairShareDensity.partition m (fun v => if v i=b then q^HotReadout.violations F v else 0)
  rw [show (∑ x : Micro k n, if decode m x i=b then q^energy m F x else 0)=_ from num, partition]
  exact mul_div_mul_left _ _ (by positivity)

theorem raw_pair (w : Word) (q : ℚ) (positive : 0<q)
    (i j : Site (anchors (ClauseParityFixedInput.spinCount w.length)) (ClauseParityFixedInput.spinCount w.length))
    (a b : Bool) :
    pairRead (masks _) (ClauseParityFixedInput.board w) q i j a b =
      if i=j then (if a=b then 1/2 else 0) else 1/4 :=
  warm_pair _ (PairShareDensity.layout_card _) (PairShareDensity.layout_injective _) _ q positive i j a b

/-- For every width-three formula on 100 logical bits, including unsatisfiable ones. -/
theorem hundred (F : Formula 100) (narrow : ∀c∈F, c.length≤3) (q : ℚ) (positive : 0<q) :
    let m := PairShareDensity.layout (k:=15) (n:=100) (by decide)
    Fintype.card (Site 15 100)=115 ∧
    (∀c∈F, (addresses m c).card≤9) ∧
    ((∃v, F.eval v=true) ↔ ∃x, energy m F x=0) ∧
    Gibbs.partition (energy m F) q=32768 * Gibbs.partition (HotReadout.violations F) q ∧
    ∀i j a b, pairRead m F q i j a b=if i=j then (if a=b then 1/2 else 0) else 1/4 := by
  dsimp only
  refine ⟨by decide, fun c hc => ?_, logical_iff .., ?_, ?_⟩
  · exact (width _ (PairShareDensity.layout_card _) c).trans (Nat.mul_le_mul_left 3 (narrow c hc))
  · rw [partition]; norm_num
  · exact warm_pair _ (PairShareDensity.layout_card _) (PairShareDensity.layout_injective _) F q positive

end PhysicalPnp.PairShareBoard
