import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-!
At positive sample distances in increasing order, give each cap its incoming
secant slope minus its outgoing slope. The outgoing slope after the last
sample is zero. This constructs a finite clipped-distance law that agrees at
every sample, even when the original concave law is discontinuous at zero.
-/

namespace PhysicalPnp.SignedCutConcaveLaw

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def secant (f : K → K) (x y : K) := (f y - f x)/(y-x)

def nextSlope (f : K → K) (x : K) : List K → K
  | [] => 0
  | y :: _ => secant f x y

/-- Entries have the form (cap, weight). -/
def pieces (f : K → K) (x : K) : List K → List (K × K)
  | [] => []
  | y :: ys => (y, secant f x y - nextSlope f y ys) :: pieces f y ys

def value (L : List (K × K)) (t : K) := (L.map (fun p => p.2 * min t p.1)).sum

omit [IsStrictOrderedRing K] in
theorem value_cons (s a t : K) (L : List (K × K)) :
    value ((s,a)::L) t = a * min t s + value L t := rfl

omit [IsStrictOrderedRing K] in
private theorem below (f : K → K) (x t : K) (xs : List K) (low : ∀ y ∈ xs, t ≤ y) :
    value (pieces f x xs) t = t * nextSlope f x xs := by
  induction xs generalizing x with
  | nil => simp [value, pieces, nextSlope]
  | cons y ys ih =>
    rw [pieces, value_cons, min_eq_left (low y (by simp)),
      ih y (fun z hz => low z (List.mem_cons_of_mem _ hz))]
    simp only [nextSlope]
    ring

private theorem hit (f : K → K) (x : K) (xs : List K)
    (order : (x::xs).Pairwise (· < ·)) (t : K) (ht : t ∈ x::xs) :
    value (pieces f x xs) t = f t - f x + x * nextSlope f x xs := by
  induction xs generalizing x t with
  | nil =>
    simp only [List.mem_singleton] at ht
    simp [ht, value, pieces, nextSlope]
  | cons y ys ih =>
    obtain ⟨after, ordered⟩ := List.pairwise_cons.mp order
    rcases List.mem_cons.mp ht with same | ht
    · subst t
      simpa only [sub_self, zero_add] using below f x x (y::ys) (fun z hz => (after z hz).le)
    · have yt : y ≤ t := by
        rcases List.mem_cons.mp ht with rfl | tail
        · exact le_rfl
        · exact ((List.pairwise_cons.mp ordered).1 _ tail).le
      rw [pieces, value_cons, min_eq_right yt, ih y ordered t ht]
      simp only [nextSlope]
      have rise : secant f x y * (y-x) = f y-f x :=
        div_mul_cancel₀ _ (sub_ne_zero.mpr (after y (by simp)).ne')
      nlinarith only [rise]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem piece_caps (f : K → K) (x : K) (xs : List K) :
    (pieces f x xs).map Prod.fst = xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp [pieces, ih]

/-- It suffices to check adjacent-secant inequalities on the finite set of
knots used by the calculation. The set can include the zero anchor. -/
def FallingSlopes (f : K → K) (s : Set K) :=
  ∀ ⦃x y z⦄, x ∈ s → y ∈ s → z ∈ s → x < y → y < z → secant f y z ≤ secant f x y

theorem falling_of_concave {f : K → K} {s : Set K} (hc : ConcaveOn K s f) :
    FallingSlopes f s :=
  fun _ _ _ hx _ hz hxy hyz => hc.slope_anti_adjacent hx hz hxy hyz

private theorem positive_weights {f : K → K} {s : Set K} (mono : MonotoneOn f s)
    (fall : FallingSlopes f s) (x : K) (xs : List K) (order : (x::xs).Pairwise (· < ·))
    (domain : ∀ z ∈ x::xs, z ∈ s) (p : K × K) (hp : p ∈ pieces f x xs) : 0 ≤ p.2 := by
  induction xs generalizing x p with
  | nil => simp [pieces] at hp
  | cons y ys ih =>
    obtain ⟨after, ordered⟩ := List.pairwise_cons.mp order
    have xy := after y (by simp)
    have hx := domain x (by simp)
    have hy := domain y (by simp)
    have tail (z) (hz : z ∈ y::ys) := domain z (List.mem_cons_of_mem _ hz)
    rcases List.mem_cons.mp hp with rfl | hp
    · change 0 ≤ secant f x y - nextSlope f y ys
      cases ys with
      | nil => simpa [nextSlope, secant] using div_nonneg (sub_nonneg.mpr (mono hx hy xy.le)) (sub_nonneg.mpr xy.le)
      | cons z zs =>
        exact sub_nonneg.mpr (fall hx hy (tail z (by simp)) xy ((List.pairwise_cons.mp ordered).1 z (by simp)))
    · exact ih y ordered tail p hp

def samples (S : Finset K) := (S.filter (0 < ·)).sort (· ≤ ·)

def table (f : K → K) (S : Finset K) := pieces f 0 (samples S)

section SampleFacts
omit [IsStrictOrderedRing K]

theorem mem_samples (S : Finset K) (t : K) : t ∈ samples S ↔ t ∈ S ∧ 0 < t := by
  simp [samples]

private theorem sample_order (S : Finset K) : ((0 : K)::samples S).Pairwise (· < ·) :=
  List.pairwise_cons.mpr ⟨fun t ht => ((mem_samples S t).mp ht).2, Finset.sort_sorted_lt _⟩

theorem caps (f : K → K) (S : Finset K) :
    (table f S).map Prod.fst = samples S := piece_caps _ _ _

theorem length_table (f : K → K) (S : Finset K) :
    (table f S).length = (S.filter (0 < ·)).card := by
  simpa [samples] using congrArg List.length (caps f S)

theorem cap_mem {f : K → K} {S : Finset K} {p : K × K} (hp : p ∈ table f S) :
    p.1 ∈ S ∧ 0 < p.1 := by
  apply (mem_samples S p.1).mp
  rw [← caps f S]
  exact List.mem_map.mpr ⟨p, hp, rfl⟩

end SampleFacts

/-- Interpolation itself holds for any law through zero. Monotonicity and
concavity are needed to guarantee the signs of its coefficients. -/
theorem agrees {f : K → K} (zero : f 0 = 0) {S : Finset K} {t : K} (ht : t ∈ S) (nonneg : 0 ≤ t) :
    value (table f S) t = f t := by
  have mem : t ∈ (0 : K)::samples S := by
    rcases eq_or_lt_of_le nonneg with eq | pos
    · simp [← eq]
    · exact List.mem_cons_of_mem _ ((mem_samples S t).mpr ⟨ht,pos⟩)
  simpa only [zero, sub_zero, zero_mul, add_zero, table] using hit f 0 (samples S) (sample_order S) t mem

theorem weight_nonneg {f : K → K} {S : Finset K} {s : Set K} (h0 : 0 ∈ s)
    (domain : ∀ t ∈ S, t ∈ s) (mono : MonotoneOn f s) (fall : FallingSlopes f s)
    {p : K × K} (hp : p ∈ table f S) : 0 ≤ p.2 := by
  refine positive_weights mono fall 0 (samples S) (sample_order S) ?_ p hp
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact h0
  · exact domain t ((mem_samples S t).mp ht).1

/-- Nonnegative clipped-distance synthesis on an arbitrary finite set of
unit-band samples. Caps belong to the sample and the length counts its
distinct positive distances exactly. -/
theorem interpolate (f : K → K) (S : Finset K) (domain : ∀ t ∈ S, t ∈ Set.Icc 0 1)
    (zero : f 0 = 0) (mono : MonotoneOn f (Set.Icc 0 1)) (hc : ConcaveOn K (Set.Icc 0 1) f) :
    ∃ L : List (K × K), L.length = (S.filter (0 < ·)).card ∧
      (∀ p ∈ L, p.1 ∈ S ∧ 0 < p.1 ∧ 0 ≤ p.2) ∧
      ∀ t ∈ S, (L.map (fun p => p.2 * min t p.1)).sum = f t := by
  refine ⟨table f S, length_table f S, ?_, fun t ht => agrees zero ht (domain t ht).1⟩
  intro p hp
  exact ⟨(cap_mem hp).1, (cap_mem hp).2,
    weight_nonneg (s := Set.Icc (0 : K) 1) ⟨le_rfl,zero_le_one⟩ domain mono (falling_of_concave hc) hp⟩

end PhysicalPnp.SignedCutConcaveLaw
