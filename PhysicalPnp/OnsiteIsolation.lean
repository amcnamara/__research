import PhysicalPnp.IsolationAdvice
import PhysicalPnp.HotReadout
import PhysicalPnp.WitnessIsolation
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Powerset

/-! Random integer energies on witness bits and the singular-coordinate isolation bound. -/

namespace PhysicalPnp.OnsiteIsolation

abbrev Witness (d : ℕ) := Finset (Fin d)
abbrev Family (d : ℕ) := Finset (Witness d)
abbrev Draw (d q : ℕ) := Fin d → Fin q
abbrev Costs (d q : ℕ) := Fin d → Fin q → ℕ

def energy {d q : ℕ} (c : Costs d q) (w : Draw d q) (x : Witness d) : ℕ := ∑ i ∈ x, c i (w i)

def minima {d q : ℕ} (c : Costs d q) (f : Family d) (w : Draw d q) : Family d :=
  f.filter (fun x => ∀ y ∈ f, energy c w x ≤ energy c w y)

def good {d q : ℕ} (c : Costs d q) (f : Family d) : Finset (Draw d q) :=
  Finset.univ.filter (fun w => (minima c f w).card = 1)

def bad {d q : ℕ} (c : Costs d q) (f : Family d) : Finset (Draw d q) :=
  Finset.univ.filter (fun w => (minima c f w).card ≠ 1)

def active {d : ℕ} (f : Family d) : Finset (Fin d) :=
  Finset.univ.filter (fun i => (∃ x ∈ f, i ∈ x) ∧ ∃ y ∈ f, i ∉ y)

/-- Some minimum includes i and some minimum omits it. -/
def singular {d q : ℕ} (c : Costs d q) (f : Family d) (i : Fin d) : Finset (Draw d q) :=
  Finset.univ.filter (fun w => (∃ x ∈ minima c f w, i ∈ x) ∧ ∃ y ∈ minima c f w, i ∉ y)

theorem minima_nonempty {d q : ℕ} (c : Costs d q) {f : Family d} (pos : f.Nonempty) (w : Draw d q) :
    (minima c f w).Nonempty := by
  obtain ⟨x,hx,le⟩ := f.exists_min_image (energy c w) pos
  exact ⟨x, Finset.mem_filter.mpr ⟨hx,le⟩⟩

theorem partition {d q : ℕ} (c : Costs d q) (f : Family d) :
    (good c f).card + (bad c f).card = q^d := by
  simpa [good,bad,Draw] using Finset.filter_card_add_filter_neg_card_eq_card
    (s := (Finset.univ : Finset (Draw d q))) (fun w => (minima c f w).card = 1)

private theorem bad_covered {d q : ℕ} (c : Costs d q) {f : Family d} (pos : f.Nonempty) :
    bad c f ⊆ (active f).biUnion (singular c f) := by
  intro w hw
  have ne := (Finset.mem_filter.mp hw).2
  have hp := Finset.card_pos.mpr (minima_nonempty c pos w)
  obtain ⟨x,hx,y,hy,diff⟩ := Finset.one_lt_card.mp (show 1 < (minima c f w).card by omega)
  have varying : ∃ i, ¬ (i ∈ x ↔ i ∈ y) := by
    by_contra! same
    exact diff (Finset.ext same)
  obtain ⟨i,hi⟩ := varying
  have pair : (∃ a ∈ minima c f w, i ∈ a) ∧ ∃ b ∈ minima c f w, i ∉ b := by
    by_cases xi : i ∈ x
    · exact ⟨⟨x,hx,xi⟩,⟨y,hy,fun yi => hi ⟨fun _ => yi,fun _ => xi⟩⟩⟩
    · have yi : i ∈ y := by
        by_contra no
        exact hi ⟨fun h => (xi h).elim,fun h => (no h).elim⟩
      exact ⟨⟨y,hy,yi⟩,⟨x,hx,xi⟩⟩
  obtain ⟨⟨a,ha,ia⟩,⟨b,hb,ib⟩⟩ := pair
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ⟨a,(Finset.mem_filter.mp ha).1,ia⟩,⟨b,(Finset.mem_filter.mp hb).1,ib⟩⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨a,ha,ia⟩,⟨b,hb,ib⟩⟩⟩

private def away {d q : ℕ} (c : Costs d q) (w : Draw d q) (i : Fin d) (x : Witness d) :=
  ∑ j ∈ x.erase i, c j (w j)

private theorem energy_at {d q : ℕ} (c : Costs d q) (w : Draw d q) (i : Fin d) (x : Witness d) :
    energy c w x = away c w i x + if i ∈ x then c i (w i) else 0 := by
  by_cases hi : i ∈ x
  · exact (if_pos hi) ▸ (Finset.sum_erase_add x (fun j => c j (w j)) hi).symm
  · simp [away,energy,hi]

private theorem away_eq {d q : ℕ} {u v : Draw d q} (c : Costs d q) (i : Fin d)
    (same : ∀ j ≠ i, u j = v j) (x : Witness d) : away c u i x = away c v i x :=
  Finset.sum_congr rfl (fun j hj => congrArg (c j) (same j (Finset.mem_erase.mp hj).1))

/-- Raising a coordinate strictly would move every containing set above an old omitting minimum. -/
private theorem crossing {d q : ℕ} {u v : Draw d q} (c : Costs d q) {f : Family d} (i : Fin d)
    (same : ∀ j ≠ i, u j = v j)
    (out : ∃ a ∈ minima c f u, i ∉ a) (inside : ∃ b ∈ minima c f v, i ∈ b) :
    c i (v i) ≤ c i (u i) := by
  obtain ⟨a,ha,ia⟩ := out
  obtain ⟨b,hb,ib⟩ := inside
  obtain ⟨af,leastA⟩ := Finset.mem_filter.mp ha
  obtain ⟨bf,leastB⟩ := Finset.mem_filter.mp hb
  have lower := leastA b bf
  have upper := leastB a af
  simp only [energy_at c u i, energy_at c v i, if_neg ia, if_pos ib, Nat.add_zero,
    away_eq c i same] at lower upper
  omega

/-- Drop site i. Its remaining coordinates identify at most one singular full draw. -/
theorem singular_card {d q : ℕ} (c : Costs (d+1) q) (injective : ∀ i, Function.Injective (c i))
    (f : Family (d+1)) (i : Fin (d+1)) : (singular c f i).card ≤ q^d := by
  have bound := Finset.card_le_card_of_injOn (s := singular c f i) (t := Finset.univ)
    (fun w => i.removeNth w) (fun _ _ => Finset.mem_univ _) (by
      intro u hu v hv eq
      have same (j : Fin (d+1)) (ne : j ≠ i) : u j = v j := by
        obtain ⟨a,rfl⟩ := (i.eq_self_or_eq_succAbove j).resolve_left ne
        exact congrFun eq a
      obtain ⟨uin,uout⟩ := (Finset.mem_filter.mp hu).2
      obtain ⟨vin,vout⟩ := (Finset.mem_filter.mp hv).2
      have atI := injective i (le_antisymm (crossing c i (fun j ne => (same j ne).symm) vout uin)
        (crossing c i same uout vin))
      funext j
      by_cases atSite : j = i
      · exact atSite ▸ atI
      · exact same j atSite)
  simpa using bound

/-- Only coordinates that actually vary across the family enter the union bound. -/
theorem bad_count {d q : ℕ} (c : Costs (d+1) q) (injective : ∀ i, Function.Injective (c i))
    {f : Family (d+1)} (pos : f.Nonempty) : (bad c f).card ≤ (active f).card * q^d := by
  calc
    _ ≤ ((active f).biUnion (singular c f)).card := Finset.card_le_card (bad_covered c pos)
    _ ≤ ∑ i ∈ active f, (singular c f i).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ active f, q^d := Finset.sum_le_sum (fun i _ => singular_card c injective f i)
    _ = _ := by simp

theorem bad_fraction {d q : ℕ} (c : Costs d q) (injective : ∀ i, Function.Injective (c i))
    {f : Family d} (pos : f.Nonempty) : (bad c f).card * q ≤ (active f).card * q^d := by
  cases d with
  | zero =>
    have none : active f = ∅ := Finset.eq_empty_of_isEmpty _
    have noBad := Finset.card_le_card (bad_covered c pos)
    simp [none] at noBad ⊢
    exact Or.inl noBad
  | succ d =>
    have bound := Nat.mul_le_mul_right q (bad_count c injective pos)
    simpa only [pow_succ, Nat.mul_assoc] using bound

/-- Ordinary independent labels 1,...,q at every coordinate. -/
def onsite (d q : ℕ) : Costs d q := fun _ a => a.val + 1

theorem onsite_injective (d q : ℕ) (i : Fin d) : Function.Injective (onsite d q i) :=
  fun _ _ h => Fin.ext (Nat.add_right_cancel h)

theorem half_isolate {d q : ℕ} (c : Costs d q) (injective : ∀ i, Function.Injective (c i))
    {f : Family d} (pos : f.Nonempty) (alphabet : 2*(active f).card ≤ q) (nonzero : 0 < q) :
    q^d ≤ 2 * (good c f).card := by
  have misses := bad_fraction c injective pos
  have bal := partition c f
  have stronger : 2*(bad c f).card*q ≤ q^d*q := by
    calc
      _ = 2*((bad c f).card*q) := by ring
      _ ≤ 2*((active f).card*q^d) := Nat.mul_le_mul_left _ misses
      _ = (2*(active f).card)*q^d := by ring
      _ ≤ q*q^d := Nat.mul_le_mul_right _ alphabet
      _ = _ := Nat.mul_comm ..
  have le := Nat.le_of_mul_le_mul_right stronger nonzero
  omega

theorem mvv_half {d : ℕ} (f : Family d) (pos : f.Nonempty) :
    (2*d)^d ≤ 2 * (good (onsite d (2*d)) f).card := by
  cases d with
  | zero =>
    have none : active f = ∅ := Finset.eq_empty_of_isEmpty _
    have cover : (bad (onsite 0 0) f).card ≤ 0 :=
      (Finset.card_le_card (bad_covered (onsite 0 0) pos)).trans_eq (by simp [none])
    have part := partition (onsite 0 0) f
    rw [pow_zero] at part
    change 1 ≤ 2 * (good (onsite 0 0) f).card
    omega
  | succ d =>
    apply half_isolate _ (onsite_injective _ _) pos _ (by omega)
    exact Nat.mul_le_mul_left _ (by simpa using (active f).card_le_univ)

/-- A power-of-two alphabet allows equally likely labels from fixed-length strings of fair bits. -/
theorem dyadic_alphabet {d : ℕ} (positive : 0 < d) {f : Family d} (pos : f.Nonempty) :
    let q := 2 ^ (d.log2 + 2)
    2*d ≤ q ∧ q ≤ 4*d ∧ q^d ≤ 2 * (good (onsite d q) f).card := by
  have lo := Nat.log2_self_le positive.ne'
  have hi := (Nat.log2_lt positive.ne').mp (Nat.lt_succ_self d.log2)
  rw [pow_succ] at hi
  have large : 2*d ≤ 2 ^ (d.log2+2) := by rw [pow_succ, pow_succ]; omega
  refine ⟨large, ?_, half_isolate _ (onsite_injective _ _) pos ?_ (pow_pos (by decide) _)⟩
  · rw [pow_succ, pow_succ]
    omega
  · exact (Nat.mul_le_mul_left 2 (show (active f).card ≤ d by simpa using (active f).card_le_univ)).trans large

/-- A unique minimum in integer energy has a gap of at least one to every other feasible state. -/
theorem unit_gap {d q : ℕ} (c : Costs d q) (f : Family d) (w : Draw d q) :
    w ∈ good c f ↔ ∃ x ∈ f, ∀ y ∈ f, y ≠ x → energy c w x + 1 ≤ energy c w y := by
  simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_one]
  constructor
  · rintro ⟨x,hx⟩
    have xm : x ∈ minima c f w := hx ▸ Finset.mem_singleton_self x
    obtain ⟨xf,lower⟩ := Finset.mem_filter.mp xm
    refine ⟨x,xf,fun y yf ne => ?_⟩
    have le := lower y yf
    by_contra! no
    have same : energy c w y = energy c w x := by omega
    have ym : y ∈ minima c f w := Finset.mem_filter.mpr ⟨yf,fun a ha => same ▸ lower a ha⟩
    simp [hx, ne] at ym
  · rintro ⟨x,xf,gap⟩
    refine ⟨x, ?_⟩
    ext y
    simp only [minima, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨yf,least⟩
      by_cases same : y = x
      · exact same
      · have h := gap y yf same
        have lower := least x xf
        omega
    · rintro rfl
      refine ⟨xf,fun a ha => ?_⟩
      by_cases eq : a = y
      · simp [eq]
      · exact Nat.le_of_succ_le (gap a ha eq)

theorem bandwidth {d q : ℕ} (w : Draw d q) (x : Witness d) : energy (onsite d q) w x ≤ d*q := by
  calc
    _ ≤ ∑ _ ∈ x, q := Finset.sum_le_sum (fun i _ => (w i).isLt)
    _ = x.card*q := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by simpa using x.card_le_univ)

/-- Embed labels in the alphabet with one extra value and subtract one on the selected sites. -/
def favor {d q : ℕ} (w : Draw d q) (x : Witness d) : Draw d (q+1) :=
  fun i => if i ∈ x then (w i).castSucc else (w i).succ

private theorem favor_energy {d q : ℕ} (w : Draw d q) (x y : Witness d) :
    energy (onsite d (q+1)) (favor w x) y + (y ∩ x).card =
      energy (onsite d (q+1)) (fun i => (w i).succ) y := by
  have cap : (y ∩ x).card = ∑ i ∈ y, if i ∈ x then 1 else 0 := by simp [Finset.sum_boole]
  rw [cap, energy, energy, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ x <;> simp [onsite,favor,hi]

private theorem favor_gap {d q : ℕ} (w : Draw d q) {f : Family d} {x : Witness d}
    (xm : x ∈ minima (onsite d (q+1)) f (fun i => (w i).succ)) (y : Witness d) (yf : y ∈ f) (ne : y ≠ x) :
    energy (onsite d (q+1)) (favor w x) x + 1 ≤ energy (onsite d (q+1)) (favor w x) y := by
  by_cases sub : x ⊆ y
  · have reverse : ¬ y ⊆ x := fun rev => ne (Finset.Subset.antisymm rev sub)
    obtain ⟨i,iy,ix⟩ := Finset.not_subset.mp reverse
    exact Finset.sum_lt_sum_of_subset sub iy ix (Nat.succ_pos _) (fun _ _ _ => Nat.zero_le _)
  · have few : (y ∩ x).card < x.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right,fun e =>
        sub (Finset.inter_eq_right.mp e)⟩)
    have xE := favor_energy w x x
    have yE := favor_energy w x y
    rw [Finset.inter_self] at xE
    have lower := (Finset.mem_filter.mp xm).2 y yf
    omega

/-- Ta-Shma's finite count. With q+1 consecutive positive labels, q^d assignments isolate. -/
theorem tashma_count {d q : ℕ} {f : Family d} (pos : f.Nonempty) :
    q^d ≤ (good (onsite d (q+1)) f).card := by
  classical
  have existsMin (w : Draw d q) := minima_nonempty (onsite d (q+1)) pos (fun i => (w i).succ)
  let pick (w : Draw d q) := (existsMin w).choose
  have chosen (w : Draw d q) := (existsMin w).choose_spec
  have feasible (w : Draw d q) : pick w ∈ f := (Finset.mem_filter.mp (chosen w)).1
  have bound := Finset.card_le_card_of_injOn (s := Finset.univ) (t := good (onsite d (q+1)) f)
    (fun w => favor w (pick w)) (fun w _ => (unit_gap _ _ _).mpr
      ⟨pick w,feasible w,favor_gap w (chosen w)⟩) (by
      intro u _ v _ same
      have eq : pick u = pick v := by
        by_contra diff
        have hu := favor_gap u (chosen u) (pick v) (feasible v) (Ne.symm diff)
        have hv := favor_gap v (chosen v) (pick u) (feasible u) diff
        change favor u (pick u) = favor v (pick v) at same
        change energy _ (favor u (pick u)) (pick u) + 1 ≤ energy _ (favor u (pick u)) (pick v) at hu
        rw [same] at hu
        change energy _ (favor v (pick v)) (pick v) + 1 ≤ energy _ (favor v (pick v)) (pick u) at hv
        omega
      funext i
      have site := congrFun same i
      change favor u (pick u) i = favor v (pick v) i at site
      rw [eq] at site
      by_cases hi : i ∈ pick v <;> simpa [favor, hi] using site)
  simpa [Draw] using bound

/-- The error perturbing an occupied site is the same for every state containing it. -/
def errorSum {d : ℕ} (δ : Fin d → ℝ) (x : Witness d) : ℝ := ∑ i, if i ∈ x then δ i else 0

theorem error_difference {d : ℕ} (δ : Fin d → ℝ) {ε : ℝ} (nonneg : 0 ≤ ε) (small : ∀ i, |δ i| ≤ ε)
    (x y : Witness d) : errorSum δ x - errorSum δ y ≤ d * ε := by
  rw [errorSum, errorSum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _ : Fin d, ε := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨lo,hi⟩ := abs_le.mp (small i)
      by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;> simp [hx,hy] <;> linarith
    _ = _ := by simp

theorem robust_gap {d : ℕ} (H : Witness d → ℕ) {x : Witness d}
    (gap : ∀ y ≠ x, H x + 1 ≤ H y) (δ : Fin d → ℝ) {ε : ℝ}
    (nonneg : 0 ≤ ε) (small : ∀ i, |δ i| ≤ ε) (budget : (d:ℝ)*ε < 1) (y : Witness d) (ne : y ≠ x) :
    (H x : ℝ) + errorSum δ x < (H y : ℝ) + errorSum δ y := by
  have le : (H x : ℝ) + 1 ≤ H y := by exact_mod_cast gap y ne
  linarith [error_difference δ nonneg small x y]

/-- This penalty requires evaluating feasibility. It turns the constrained problem into an energy
on the full cube and preserves the feasible minimum and its integer gap. -/
def penalized {d q : ℕ} (f : Family d) (w : Draw d q) (x : Witness d) : ℕ :=
  energy (onsite d q) w x + if x ∈ f then 0 else d*q+1

theorem below_penalty_iff {d q : ℕ} (f : Family d) (w : Draw d q) :
    (∃ x, penalized f w x ≤ d*q) ↔ f.Nonempty := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨x, ?_⟩
    by_contra out
    simp [penalized,out] at h
    omega
  · rintro ⟨x,hx⟩
    exact ⟨x,by simpa [penalized,hx] using bandwidth w x⟩

theorem full_gap {d q : ℕ} {f : Family d} {w : Draw d q} (isolated : w ∈ good (onsite d q) f) :
    ∃ x ∈ f, ∀ y ≠ x, penalized f w x + 1 ≤ penalized f w y := by
  obtain ⟨x,hx,gap⟩ := (unit_gap _ _ _).mp isolated
  refine ⟨x,hx,fun y ne => ?_⟩
  by_cases hy : y ∈ f
  · simpa [penalized,hx,hy] using gap y hy ne
  · simp only [penalized,if_pos hx,if_neg hy,Nat.add_zero]
    have := bandwidth w x
    omega

/-- One energy assignment serving every possible two-witness family must distinguish
every subset sum. This requires exponentially many different energy values. -/
theorem universal_bandwidth {d q : ℕ} (w : Draw d q)
    (allPairs : ∀ x y : Witness d, w ∈ good (onsite d q) {x,y}) : 2^d ≤ d*q+1 := by
  have inj : Function.Injective (energy (onsite d q) w) := by
    intro x y eq
    by_contra ne
    obtain ⟨a,ha,gap⟩ := (unit_gap _ _ _).mp (allPairs x y)
    rcases Finset.mem_insert.mp ha with rfl | ha
    · have h := gap y (by simp) (Ne.symm ne)
      omega
    · obtain rfl := Finset.mem_singleton.mp ha
      have h := gap x (by simp) ne
      omega
  have bound := Finset.card_le_card_of_injOn (s := Finset.univ) (t := Finset.range (d*q+1))
    (energy (onsite d q) w) (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (bandwidth w x)))
    (fun _ _ _ _ eq => inj eq)
  simpa [Witness] using bound

/-- Each violated clause contributes the same coefficient. The additional terms are one-site weights. -/
def cnfEnergy {d q : ℕ} (f : Std.Sat.CNF (Fin d)) (w : Draw d q) (x : Witness d) : ℕ :=
  energy (onsite d q) w x + (d*q+1) * HotReadout.violations f (WitnessIsolation.asBits x)

private theorem feasible_energy {d q : ℕ} {f : Std.Sat.CNF (Fin d)} (w : Draw d q) {x : Witness d}
    (hx : x ∈ WitnessIsolation.modelSet f) : cnfEnergy f w x = energy (onsite d q) w x := by
  simp [cnfEnergy, (HotReadout.violations_zero ..).mpr (Finset.mem_filter.mp hx).2]

private theorem penalized_le_cnf {d q : ℕ} (f : Std.Sat.CNF (Fin d)) (w : Draw d q) (x : Witness d) :
    penalized (WitnessIsolation.modelSet f) w x ≤ cnfEnergy f w x := by
  by_cases hx : x ∈ WitnessIsolation.modelSet f
  · simp [feasible_energy w hx, penalized, hx]
  · have hv : 0 < HotReadout.violations f (WitnessIsolation.asBits x) := by
      by_contra! zero
      exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (HotReadout.violations_zero ..).mp (by omega)⟩)
    have mul := Nat.mul_le_mul_left (d*q+1) (show 1 ≤ _ from hv)
    simpa [penalized,cnfEnergy,hx] using mul

theorem cnf_bandwidth {d q : ℕ} (f : Std.Sat.CNF (Fin d)) (w : Draw d q) (x : Witness d) :
    cnfEnergy f w x ≤ d*q + (d*q+1) * f.length :=
  Nat.add_le_add (bandwidth w x) (Nat.mul_le_mul_left _ (HotReadout.violations_le ..))

theorem cnf_cutoff {d q : ℕ} (f : Std.Sat.CNF (Fin d)) (w : Draw d q) :
    (∃ x, cnfEnergy f w x ≤ d*q) ↔ ∃ a, f.eval a = true := by
  rw [← WitnessIsolation.modelSet_nonempty]
  constructor
  · rintro ⟨x,low⟩
    exact (below_penalty_iff _ w).mp ⟨x,(penalized_le_cnf f w x).trans low⟩
  · rintro ⟨x,hx⟩
    exact ⟨x,by rw [feasible_energy w hx]; exact bandwidth w x⟩

theorem cnf_ground_gap {d q : ℕ} (f : Std.Sat.CNF (Fin d)) {w : Draw d q}
    (isolated : w ∈ good (onsite d q) (WitnessIsolation.modelSet f)) :
    ∃ x ∈ WitnessIsolation.modelSet f, ∀ y ≠ x, cnfEnergy f w x + 1 ≤ cnfEnergy f w y := by
  obtain ⟨x,hx,gap⟩ := full_gap isolated
  refine ⟨x,hx,fun y ne => ?_⟩
  simpa [penalized, hx, feasible_energy w hx] using (gap y ne).trans (penalized_le_cnf f w y)

theorem verifier_cutoff (V : Machine) (input : Word) (s t q : ℕ) (total : Thermal.TotalAt V input s t)
    (w : Draw (HistoryCNF.variableCount (HistoryCNF.siteCount V) s (t+t+1)) q) :
    (∃ x, cnfEnergy (ParsimoniousCNF.verifierCNF V input s t) w x ≤
      HistoryCNF.variableCount (HistoryCNF.siteCount V) s (t+t+1) * q) ↔ Thermal.Accepts V input s t :=
  (cnf_cutoff _ w).trans (ParsimoniousCNF.verifierCNF_sat_iff V input s t total)

example : (good (onsite 2 4) ({{0},{1}} : Family 2)).card = 12 ∧
    (bad (onsite 2 4) ({{0},{1}} : Family 2)).card = 4 := by decide

end PhysicalPnp.OnsiteIsolation
