import PhysicalPnp.SignedCutQubitBasis

/-!
Read the classical flag and the fixed Z basis on each independently prepared
copy. For these five states, on the support of one endpoint the other endpoint
has pointwise smaller likelihood. The overlap of the product records then
equals the corresponding power of the one-copy overlap.
-/

namespace PhysicalPnp.SignedCutQubitCopies

open FlaggedQubit (UnitAxis dot)
open SignedCutSpindle (Vertex Bond ising)
open SignedCutQubitSpindle (rim axis length)
open SignedCutQubitCommon (Measurement law tv basisMeasurement delta)
noncomputable section

section Records

variable {A : Type*} [Fintype A]

def record (p : A → ℝ) (x : Fin t → A) := ∏ i, p (x i)
def overlap (p q : A → ℝ) := ∑ o, min (p o) (q o)
def distance (p q : A → ℝ) := (∑ o, |p o-q o|)/2

theorem record_mass (p : A → ℝ) (t : ℕ) :
    (∑ x : Fin t → A, record p x) = (∑ o, p o)^t := by
  rw [show (∑ x : Fin t → A, record p x) = ∏ _ : Fin t, ∑ o, p o from
    (Fintype.prod_sum (fun _ : Fin t => p)).symm]
  simp

theorem distance_eq (p q : A → ℝ) (hp : ∑ o, p o = 1) (hq : ∑ o, q o = 1) :
    distance p q = 1 - overlap p q := by
  have abs_min (x y : ℝ) : |x-y| = x+y-2*min x y := by
    by_cases h : x ≤ y
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right (le_of_not_ge h), abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]; ring
  simp only [distance, overlap, abs_min, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hp, hq]
  ring

theorem distance_le_one {p q : A → ℝ} (p0 : ∀ o, 0 ≤ p o) (q0 : ∀ o, 0 ≤ q o)
    (hp : ∑ o, p o = 1) (hq : ∑ o, q o = 1) : distance p q ≤ 1 := by
  rw [distance_eq p q hp hq]
  exact sub_le_self _ (Finset.sum_nonneg fun o _ => le_min (p0 o) (q0 o))

/-- On every outcome with positive probability under p, q has no larger
probability. Thus a likelihood comparison only needs to test p's support. -/
def OrderedSupport (p q : A → ℝ) := ∀ o, p o = 0 ∨ q o ≤ p o

omit [Fintype A] in
private theorem record_min {p q : A → ℝ} (q0 : ∀ o, 0 ≤ q o) (order : OrderedSupport p q)
    (x : Fin t → A) : min (record p x) (record q x) = record (fun o => min (p o) (q o)) x := by
  by_cases zero : ∃ i, p (x i) = 0
  · obtain ⟨i, hi⟩ := zero
    have pz : record p x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    have mz : min (p (x i)) (q (x i)) = 0 := by rw [hi, min_eq_left (q0 _)]
    have rz : record (fun o => min (p o) (q o)) x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) mz
    rw [pz, rz]
    exact min_eq_left (show 0 ≤ record q x from Finset.prod_nonneg fun j _ => q0 (x j))
  · have le (i : Fin t) : q (x i) ≤ p (x i) := (order _).resolve_left (fun eq => zero ⟨i,eq⟩)
    have dom : record q x ≤ record p x := Finset.prod_le_prod (fun j _ => q0 (x j)) fun j _ => le j
    rw [min_eq_right dom]
    exact Finset.prod_congr rfl (fun j _ => (min_eq_right (le j)).symm)

theorem overlap_power {p q : A → ℝ} (q0 : ∀ o, 0 ≤ q o) (order : OrderedSupport p q) (t : ℕ) :
    overlap (record (t := t) p) (record q) = (overlap p q)^t := by
  simp only [overlap, record_min q0 order, record_mass]

theorem overlap_comm (p q : A → ℝ) : overlap p q = overlap q p := by
  unfold overlap
  simp_rw [min_comm (p _) (q _)]

omit [Fintype A] in
theorem all_agree (p : A → ℝ) (x : Fin t → A) : record p x ≠ 0 ↔ ∀ i, p (x i) ≠ 0 := by
  simp [record, Finset.prod_ne_zero_iff]

/-- Probability under q that every outcome belongs to the support of p. -/
def retained (p q : A → ℝ) (t : ℕ) :=
  ∑ x : Fin t → A, if record p x = 0 then 0 else record q x

theorem retained_self (p : A → ℝ) (mass : ∑ o, p o = 1) (t : ℕ) : retained p p t = 1 := by
  have same (x : Fin t → A) : (if record p x = 0 then 0 else record p x) = record p x := by
    split <;> simp_all
  simp only [retained, same, record_mass, mass, one_pow]

theorem retained_other {p q : A → ℝ} (q0 : ∀ o, 0 ≤ q o) (order : OrderedSupport p q) (t : ℕ) :
    retained p q t = (overlap p q)^t := by
  rw [← overlap_power q0 order t]
  apply Finset.sum_congr rfl
  intro x _
  by_cases zero : record p x = 0
  · rw [if_pos zero, zero]
    exact (min_eq_left (show 0 ≤ record q x from Finset.prod_nonneg fun j _ => q0 (x j))).symm
  · have le (j) := (order (x j)).resolve_left ((all_agree p x).mp zero j)
    rw [if_neg zero, min_eq_right (show record q x ≤ record p x from
      Finset.prod_le_prod (fun j _ => q0 (x j)) (fun j _ => le j))]

end Records

abbrev Outcome := Bool × Bool
abbrev State := Vertex 3
def detector : Measurement Outcome := basisMeasurement (1,0) (by norm_num [UnitAxis])
def single (v : State) := law detector v
def readout (t : ℕ) (b : Bond 3) :=
  distance (record (t := t) (single ((ising 3).left b))) (record (single ((ising 3).right b)))

theorem single_hub (f : Bool) (o : Outcome) : single (.inl f) o = if f=o.1 then 1/2 else 0 :=
  SignedCutQubitCommon.outcome_hub _ _ _ _ _

theorem single_rim (i : Fin 3) (o : Outcome) :
    single (.inr i) o = (1 + SignedCutQubitCommon.sign o.2 * (rim i).1)/4 := by
  change FlaggedQubit.rimValue (SignedCutQubitCommon.outcome (1,0) _ o.1 o.2) (rim i) = _
  rw [SignedCutQubitCommon.outcome_rim]
  simp [dot]

def rimWeight (i : Fin 3) (k : Bool) : ℝ :=
  if k then ![1/2,0,8/25] i else ![0,1/2,9/50] i

theorem corrected_law (i : Fin 3) (o : Outcome) : single (.inr i) o = rimWeight i o.2 := by
  rw [single_rim]
  rcases o with ⟨f,k⟩
  cases k <;> fin_cases i <;> norm_num [rimWeight, SignedCutQubitCommon.sign, rim, Matrix.cons_val]

theorem hub_agreement (f : Bool) (x : Fin t → Outcome) :
    record (single (.inl f)) x ≠ 0 ↔ ∀ j, (x j).1 = f := by
  rw [all_agree]
  apply forall_congr'
  intro j
  by_cases same : f = (x j).1 <;> simp [single_hub, same, eq_comm]

theorem rim_agreement (x : Fin t → Outcome) :
    (record (single (.inr 0)) x ≠ 0 ↔ ∀ j, (x j).2 = true) ∧
    (record (single (.inr 1)) x ≠ 0 ↔ ∀ j, (x j).2 = false) := by
  constructor <;> rw [all_agree] <;> apply forall_congr' <;> intro j <;>
    rw [corrected_law] <;> cases h : (x j).2 <;> norm_num [rimWeight,Matrix.cons_val]

private theorem half_bound (v : State) (o : Outcome) : single v o ≤ 1/2 := by
  rcases v with f | i
  · rw [single_hub]; split <;> norm_num
  · rw [corrected_law]; rcases o with ⟨f,k⟩
    cases k <;> fin_cases i <;> norm_num [rimWeight,Matrix.cons_val]

private theorem pure_private (v : State) (sep : v ≠ .inr 2) (o : Outcome) :
    single v o = 0 ∨ single v o = 1/2 := by
  rcases v with f | i
  · rw [single_hub]; split <;> simp
  · rw [corrected_law]; rcases o with ⟨f,k⟩
    have h : i ≠ (2 : Fin 3) := fun eq => sep (congrArg Sum.inr eq)
    fin_cases i <;> cases k <;> norm_num [rimWeight,Matrix.cons_val] at *
    all_goals exact h rfl

theorem ordered (b : Bond 3) :
    OrderedSupport (single ((ising 3).left b)) (single ((ising 3).right b)) ∨
      OrderedSupport (single ((ising 3).right b)) (single ((ising 3).left b)) := by
  have cut (u v : State) (h : u ≠ .inr 2) : OrderedSupport (single u) (single v) := by
    intro o
    rcases pure_private u h o with z | half
    · exact Or.inl z
    · exact Or.inr (half ▸ half_bound v o)
  have ends : ∀ e : Bond 3, (ising 3).left e ≠ .inr 2 ∨ (ising 3).right e ≠ .inr 2 := by decide
  exact (ends b).imp (cut _ _) (cut _ _)

/-- The one-copy mass shared by the endpoints. The last two rim entries
are the probabilities of reporting the fixed corrected bit of the pure endpoint. -/
def ambiguity : Bond 3 → ℝ
  | .inl _ => 1/2
  | .inr none => 0
  | .inr (some i) => ![0,9/25,16/25] i

theorem overlap_one (b : Bond 3) : overlap (single ((ising 3).left b)) (single ((ising 3).right b)) =
    ambiguity b := by
  have eq := distance_eq _ _ (SignedCutQubitCommon.normalized detector ((ising 3).left b)).2
    (SignedCutQubitCommon.normalized detector ((ising 3).right b)).2
  change tv detector b = 1 - overlap (single ((ising 3).left b)) (single ((ising 3).right b)) at eq
  suffices h : 1-tv detector b = ambiguity b by linarith only [eq,h]
  rcases b with ⟨f,i⟩ | (_ | i)
  · rw [detector, SignedCutQubitCommon.basis_spoke]
    norm_num [ambiguity]
  · rw [detector, SignedCutQubitCommon.basis_hub_pair]; norm_num [ambiguity]
  · rw [detector, SignedCutQubitCommon.rim_tv, SignedCutQubitCommon.basis_ratio]
    fin_cases i <;> norm_num [ambiguity, length, axis, dot, Matrix.cons_val, abs_div]

/-- Exact full-record TV, including the empty record at t = 0. -/
theorem exact_readout (t : ℕ) (b : Bond 3) : readout t b = 1 - (ambiguity b)^t := by
  let p := single ((ising 3).left b)
  let q := single ((ising 3).right b)
  have pn : ∑ o, p o = 1 := (SignedCutQubitCommon.normalized detector _).2
  have qn : ∑ o, q o = 1 := (SignedCutQubitCommon.normalized detector _).2
  have pm : ∑ x : Fin t → Outcome, record p x = 1 := by
    rw [record_mass, pn, one_pow]
  have qm : ∑ x : Fin t → Outcome, record q x = 1 := by
    rw [record_mass, qn, one_pow]
  rw [readout, distance_eq _ _ pm qm, ← overlap_one b]
  congr 1
  rcases ordered b with h | h
  · exact overlap_power (fun o => (SignedCutQubitCommon.normalized detector _).1 o) h t
  · rw [overlap_comm (record (t := t) p), overlap_comm p]
    exact overlap_power (fun o => (SignedCutQubitCommon.normalized detector _).1 o) h t

/-- For each queried pair, testing membership in the support of one endpoint
has probability one there and exactly the ambiguity power at the other. -/
theorem pair_event (t : ℕ) (b : Bond 3) :
    ∃ v w : State, ((v = (ising 3).left b ∧ w = (ising 3).right b) ∨
      (w = (ising 3).left b ∧ v = (ising 3).right b)) ∧
      retained (single v) (single v) t = 1 ∧ retained (single v) (single w) t = (ambiguity b)^t := by
  rcases ordered b with h | h
  · exact ⟨_,_,Or.inl ⟨rfl,rfl⟩, retained_self _ (SignedCutQubitCommon.normalized detector _).2 t,
      (retained_other (fun o => (SignedCutQubitCommon.normalized detector _).1 o) h t).trans
        (congrArg (·^t) (overlap_one b))⟩
  · exact ⟨_,_,Or.inr ⟨rfl,rfl⟩, retained_self _ (SignedCutQubitCommon.normalized detector _).2 t,
      (retained_other (fun o => (SignedCutQubitCommon.normalized detector _).1 o) h t).trans
        (congrArg (·^t) ((overlap_comm _ _).trans (overlap_one b)))⟩

theorem ambiguity_bound (b : Bond 3) : 0 ≤ ambiguity b ∧ ambiguity b ≤ 16/25 := by
  rcases b with e | (_ | i)
  · norm_num [ambiguity]
  · norm_num [ambiguity]
  · fin_cases i <;> norm_num [ambiguity,Matrix.cons_val]

theorem uniform_loss (t : ℕ) (b : Bond 3) : 1 - readout t b ≤ (16/25:ℝ)^t := by
  rw [exact_readout, sub_sub_cancel]
  exact pow_le_pow_left₀ (ambiguity_bound b).1 (ambiguity_bound b).2 _

/-- Two copies per output precision bit suffice uniformly for the five-state family. -/
theorem precision (bits : ℕ) (b : Bond 3) : 1 - readout (2*bits) b ≤ (1/2:ℝ)^bits := by
  apply (uniform_loss (2*bits) b).trans
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) bits

/-- Any possible test of the two t-copy states has output laws of mass one.
This comparison even allows an arbitrary outcome type and a different test
for each bond. -/
theorem benchmark {A : Type*} [Fintype A] (p q : A → ℝ)
    (p0 : ∀ o, 0 ≤ p o) (q0 : ∀ o, 0 ≤ q o) (hp : ∑ o, p o = 1) (hq : ∑ o, q o = 1)
    (t : ℕ) (b : Bond 3) : distance p q - readout t b ≤ (16/25:ℝ)^t :=
  (sub_le_sub_right (distance_le_one p0 q0 hp hq) _).trans (uniform_loss t b)

theorem four_beats_one (b : Bond 3) : 1 - readout 4 b < delta :=
  (uniform_loss 4 b).trans_lt ((by norm_num : (16/25:ℝ)^4 < 1/5).trans SignedCutQubitCommon.delta_range.1)

end
end PhysicalPnp.SignedCutQubitCopies
