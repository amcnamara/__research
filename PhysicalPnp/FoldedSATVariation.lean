import PhysicalPnp.RobustWitnessMesh
import PhysicalPnp.RobustRibbon
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! Total scalar variation required by independently exposed witness intervals
on a single unit axis. The labels, order, widths and locations of their extreme
points may all vary. Shared endpoints are allowed. -/
namespace PhysicalPnp.FoldedSAT.Variation
open RobustRibbon (Interval)
open Set MeasureTheory
open scoped BigOperators

def Rate (f : Interval → ℝ) (K : ℝ) : Prop :=
  ∀ x y, |f x-f y|≤K*|x.val-y.val|

theorem nonneg {f : Interval → ℝ} {K : ℝ} (h : Rate f K) : 0≤K := by
  let l : Interval := ⟨0,by norm_num⟩
  let r : Interval := ⟨1,by norm_num⟩
  have on := h l r
  have unit : |l.val-r.val|=1 := by norm_num [l,r]
  rw [unit,mul_one] at on
  exact (abs_nonneg _).trans on

structure Span where
  lo : Interval
  hi : Interval
  ordered : lo≤hi

def Span.width (s : Span) : ℝ := s.hi.val-s.lo.val

def Span.openPart (s : Span) : Set ℝ := Ioo s.lo.val s.hi.val

def Separate {A : Type*} (s : A → Span) : Prop :=
  Pairwise fun i j => Disjoint (s i).openPart (s j).openPart

def Cross (f : Interval → ℝ) (α : ℝ) (s : Span) : Prop :=
  (∃ x ∈ Icc s.lo s.hi,f x≤-α) ∧ (∃ y ∈ Icc s.lo s.hi,α≤f y)

def Returns (f : Interval → ℝ) (α : ℝ) (s : Span) : Prop :=
  α≤f s.lo ∧ α≤f s.hi ∧ ∃ x ∈ Icc s.lo s.hi,f x≤-α

private theorem amplitude {f : Interval → ℝ} {K α : ℝ} (lip : Rate f K) {x y : Interval}
    (low : f x≤-α) (high : α≤f y) : 2*α ≤ K*|y.val-x.val| := calc
  _ ≤ f y-f x := by linarith
  _ ≤ |f y-f x| := le_abs_self _
  _ ≤ _ := lip _ _

theorem crossing_local {f : Interval → ℝ} {K α : ℝ} (lip : Rate f K)
    (s : Span) (h : Cross f α s) : 2*α≤K*s.width := by
  rcases h with ⟨⟨x,⟨lx,xh⟩,low⟩,⟨y,⟨ly,yh⟩,high⟩⟩
  have dist : |y.val-x.val|≤s.width := by
    unfold Span.width
    rw [abs_le,neg_sub]
    exact ⟨sub_le_sub (show s.lo.val≤y.val from ly) (show x.val≤s.hi.val from xh),
      sub_le_sub (show y.val≤s.hi.val from yh) (show s.lo.val≤x.val from lx)⟩
  exact (amplitude lip low high).trans (mul_le_mul_of_nonneg_left dist (nonneg lip))

theorem return_local {f : Interval → ℝ} {K α : ℝ} (lip : Rate f K)
    (s : Span) (h : Returns f α s) : 4*α≤K*s.width := by
  rcases h with ⟨left,right,x,hx,mid⟩
  have down := amplitude lip mid left
  have up := amplitude lip mid right
  rw [abs_of_nonpos (sub_nonpos.mpr (show s.lo.val≤x.val from hx.1)),neg_sub] at down
  rw [abs_of_nonneg (sub_nonneg.mpr (show x.val≤s.hi.val from hx.2))] at up
  unfold Span.width
  linarith only [down,up]

/-- For a specified cutpoint sequence the internal endpoints cancel exactly,
including when a span has zero width. -/
theorem telescope (cuts : Fin (M+1) → Interval) :
    ∑ i : Fin M, ((cuts i.succ).val-(cuts i.castSucc).val) =
      (cuts (Fin.last M)).val-(cuts 0).val := by
  rw [Finset.sum_sub_distrib]
  have first := Fin.sum_univ_succ (fun i => (cuts i).val)
  have last := Fin.sum_univ_castSucc (fun i => (cuts i).val)
  linarith only [first,last]

/-- Summing a local cost over adjacent spans cancels every internal cutpoint.
This form allows a physical reader to use a supplied cutpoint schedule. -/
theorem sweep_bound (cuts : Fin (M+1) → Interval) {v K : ℝ} (nonnegative : 0≤K)
    (each : ∀ i : Fin M,v ≤ K*((cuts i.succ).val-(cuts i.castSucc).val)) :
    v*(M:ℝ) ≤ K := calc
  _ = ∑ _i : Fin M, v := by simp [mul_comm]
  _ ≤ ∑ i : Fin M, K*((cuts i.succ).val-(cuts i.castSucc).val) :=
    Finset.sum_le_sum fun i _ => each i
  _ = K*((cuts (Fin.last M)).val-(cuts 0).val) := by rw [← Finset.mul_sum,telescope]
  _ ≤ K := by
    have bound : (cuts (Fin.last M)).val-(cuts 0).val ≤ 1 := by
      linarith only [(cuts (Fin.last M)).2.2,(cuts 0).2.1]
    simpa using mul_le_mul_of_nonneg_left bound nonnegative

/-- For arbitrary labels and gaps, the sum of the lengths of the disjoint
open interiors is the length of their union, at most one. -/
theorem lengths {A : Type*} [Fintype A] (s : A → Span) (apart : Separate s) :
    ∑ i,(s i).width≤1 := by
  have width (i : A) : volume.real (s i).openPart = (s i).width := by
    rw [measureReal_def,Span.openPart,Real.volume_Ioo,ENNReal.toReal_ofReal]
    · rfl
    · exact sub_nonneg.mpr (s i).ordered
  have cover : (⋃ i,(s i).openPart) ⊆ Ioo (0:ℝ) 1 := by
    intro x hx
    obtain ⟨i,h⟩ := mem_iUnion.mp hx
    exact ⟨(s i).lo.2.1.trans_lt h.1,h.2.trans_le (s i).hi.2.2⟩
  calc
    _ = volume.real (⋃ i,(s i).openPart) := by
      rw [measureReal_iUnion_fintype (μ:=volume) (f:=fun i => (s i).openPart) apart
        (fun _ => measurableSet_Ioo) (fun i => by simp [Span.openPart])]
      simp_rw [width]
    _ ≤ volume.real (Ioo (0:ℝ) 1) := measureReal_mono cover (by simp)
    _ = 1 := by norm_num [measureReal_def,Real.volume_Ioo]

private theorem total {A : Type*} [Fintype A] (s : A → Span) (apart : Separate s)
    {v K : ℝ} (pos : 0≤K) (localCost : ∀ i,v≤K*(s i).width) :
    v*(Fintype.card A:ℝ)≤K := calc
  _ = ∑ _i : A, v := by simp [mul_comm]
  _ ≤ ∑ i : A, K*(s i).width := Finset.sum_le_sum fun i _ => localCost i
  _ = K*∑ i : A,(s i).width := (Finset.mul_sum ..).symm
  _ ≤ K := by simpa using mul_le_mul_of_nonneg_left (lengths s apart) pos

theorem crossing_bound {A : Type*} [Fintype A] {f : Interval → ℝ} {K α : ℝ} (lip : Rate f K)
    (s : A → Span) (apart : Separate s) (crosses : ∀ i,Cross f α (s i)) :
    2*α*(Fintype.card A:ℝ)≤K :=
  total s apart (nonneg lip) (fun i => crossing_local lip (s i) (crosses i))

theorem return_bound {A : Type*} [Fintype A] {f : Interval → ℝ} {K α : ℝ} (lip : Rate f K)
    (s : A → Span) (apart : Separate s) (returns : ∀ i,Returns f α (s i)) :
    4*α*(Fintype.card A:ℝ)≤K :=
  total s apart (nonneg lip) (fun i => return_local lip (s i) (returns i))

/-- These bounds concern a separate interval for every Boolean witness.
The interval assignment may be any function of the witness. -/
theorem all_witnesses {f : Interval → ℝ} {K α : ℝ} (lip : Rate f K)
    (s : (Fin n → Bool) → Span) (apart : Separate s) :
    ((∀ w,Cross f α (s w)) → 2*α*(2:ℝ)^n≤K) ∧
    ((∀ w,Returns f α (s w)) → 4*α*(2:ℝ)^n≤K) := by
  constructor
  · intro h
    simpa using crossing_bound lip s apart h
  · intro h
    simpa using return_bound lip s apart h

private noncomputable def scaled (m : ℕ) (pos : 0<m) (t : ℝ) (lo : 0≤t) (hi : t≤m) : Interval :=
  ⟨t/m,div_nonneg lo (Nat.cast_nonneg _),
    (div_le_one (by exact_mod_cast pos : (0:ℝ)<m)).2 hi⟩

noncomputable def regular (i : Fin M) : Span where
  lo := scaled M i.pos i.val (Nat.cast_nonneg _) (by exact_mod_cast i.isLt.le)
  hi := scaled M i.pos (i.val+1) (by positivity) (by exact_mod_cast i.isLt)
  ordered := div_le_div_of_nonneg_right (by linarith : (i.val:ℝ)≤ i.val+1) (Nat.cast_nonneg _)

theorem regular_separate (M : ℕ) : Separate (regular (M:=M)) := by
  intro i j diff
  have order (a b : Fin M) (h : a<b) : (regular a).hi.val ≤ (regular b).lo.val :=
    div_le_div_of_nonneg_right
      (show (a.val:ℝ)+1 ≤ (b.val:ℝ) by exact_mod_cast (show a.val+1≤b.val from h))
      (Nat.cast_nonneg M)
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_or_gt_of_ne diff with before|after
  · exact (hx.2.trans_le (order i j before)).asymm hy.1
  · exact (hy.2.trans_le (order j i after)).asymm hx.1

/-- The actual normalized mesh takes the values +1, -1, +1 across the
specified span for each accepting flag. -/
theorem mesh_returns (a : Vector Bool M) (i : Fin M) (hit : a.get i=true) :
    Returns (fun x => RobustWitness.Mesh.normalized a x.val) 1 (regular i) := by
  have hi : (i.val:ℝ)+1≤M := by exact_mod_cast i.isLt
  let mid := scaled M i.pos (i.val+1/2) (by positivity) (by linarith)
  obtain ⟨start,center,finish⟩ := RobustWitness.Mesh.knots a i
  rw [hit] at center
  refine ⟨?_,?_,mid,⟨?_,?_⟩,?_⟩
  · change 1≤RobustWitness.Mesh.normalized a (i.val/M)
    rw [RobustWitness.Mesh.normalized_at a i.pos,start]
  · change 1≤RobustWitness.Mesh.normalized a ((i.val+1)/M)
    rw [RobustWitness.Mesh.normalized_at a i.pos,finish]
  · exact div_le_div_of_nonneg_right (by linarith : (i.val:ℝ)≤ i.val+1/2) (Nat.cast_nonneg _)
  · exact div_le_div_of_nonneg_right (by linarith : (i.val:ℝ)+1/2≤ i.val+1) (Nat.cast_nonneg _)
  · change RobustWitness.Mesh.normalized a ((i.val+1/2)/M) ≤ -1
    rw [RobustWitness.Mesh.normalized_at a i.pos,center]
    norm_num [RobustWitness.Mesh.amplitude]

/-- The lower bound for a round trip is attained on the existing mesh for an
all-live table, including the empty table. -/
theorem all_live_exact (a : Vector Bool M) (live : ∀ i,a.get i=true) (K : ℝ) :
    Rate (fun x => RobustWitness.Mesh.normalized a x.val) K ↔ 4*(M:ℝ)≤K := by
  constructor
  · intro h
    simpa using return_bound h regular (regular_separate M) (fun i => mesh_returns a i (live i))
  · intro bound x y
    exact (RobustWitness.Mesh.normalized_error a x.val y.val).trans
      (mul_le_mul_of_nonneg_right bound (abs_nonneg _))

end PhysicalPnp.FoldedSAT.Variation
