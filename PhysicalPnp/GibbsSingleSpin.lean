import PhysicalPnp.GibbsBarrier
import Mathlib.InformationTheory.Hamming

/-! A single-site heat-bath update and any public random mixture of these
updates preserve the full discrete Gibbs law for arbitrary finite spin energies. -/

namespace PhysicalPnp.GibbsSingleSpin

open GibbsBarrier

noncomputable section

variable {α V I : Type*}

private def stay (swap : α → α) (w : α → ℝ) (x : α) := w x / (w x + w (swap x))
private def move (swap : α → α) (w : α → ℝ) (x : α) := w (swap x) / (w x + w (swap x))

/-- Resample on the two possible orientations of a proposed involution. -/
def heatBath [Fintype α] [DecidableEq α] (swap : α → α) (w : α → ℝ) (positive : ∀ x, 0<w x) : Kernel α where
  prob x y := (if y=x then stay swap w x else 0) + (if y=swap x then move swap w x else 0)
  nonneg x y := by
    apply add_nonneg
    · split <;> first | exact le_rfl | exact div_nonneg (positive x).le (add_pos (positive x) (positive _)).le
    · split <;> first | exact le_rfl | exact div_nonneg (positive _).le (add_pos (positive x) (positive _)).le
  total x := by
    simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,stay,move,div_add_div_same]
    exact div_self (add_pos (positive x) (positive _)).ne'

theorem heatBath_support [Fintype α] [DecidableEq α] (swap : α → α) (w : α → ℝ)
    (positive : ∀ x, 0<w x) {x y : α} (step : 0<(heatBath swap w positive).prob x y) : y=x ∨ y=swap x := by
  by_contra! miss
  simp [heatBath,miss.1,miss.2] at step

theorem heatBath_preserves [Fintype α] [DecidableEq α] (swap : α → α) (twice : Function.Involutive swap)
    (w : α → ℝ) (positive : ∀ x, 0<w x) (y : α) :
    (∑ x, w x * (heatBath swap w positive).prob x y) = w y := by
  have diagonal (x : α) : w x*(if y=x then stay swap w x else 0) = if x=y then w y*stay swap w y else 0 := by
    by_cases eq : x=y
    · subst x; simp
    · simp [eq,Ne.symm eq]
  have incoming (x : α) : w x*(if y=swap x then move swap w x else 0) =
      if x=swap y then w (swap y)*move swap w (swap y) else 0 := by
    by_cases eq : x=swap y
    · subst x; simp [twice y]
    · have other : y ≠ swap x := by rintro rfl; exact eq (twice x).symm
      simp [eq,other]
  simp only [heatBath,mul_add,diagonal,incoming,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp only [stay,move,twice y,add_comm (w (swap y)) (w y)]
  field_simp [(add_pos (positive y) (positive (swap y))).ne']
  ring

def flip [DecidableEq V] (i : V) (x : V → Bool) (j : V) := if j=i then !(x j) else x j

theorem flip_twice [DecidableEq V] (i : V) : Function.Involutive (flip i) := by
  intro x
  funext j
  by_cases eq : j=i <;> simp [flip,eq]

theorem flip_distance [Fintype V] [DecidableEq V] (i : V) (x : V → Bool) : hammingDist x (flip i x)=1 := by
  have one : Finset.univ.filter (fun j => x j ≠ flip i x j) = {i} := by
    ext j
    by_cases eq : j=i <;> simp [flip,eq]
  simp only [hammingDist,one,Finset.card_singleton]

def site [Fintype V] [DecidableEq V] (E : (V → Bool) → ℕ) {z : ℝ} (positive : 0<z) (i : V) :
    Kernel (V → Bool) := heatBath (flip i) (fun x => z^(E x)) (fun _ => pow_pos positive _)

theorem site_support [Fintype V] [DecidableEq V] (E : (V → Bool) → ℕ) {z : ℝ} (positive : 0<z)
    (i : V) (x y : V → Bool) (step : 0<(site E positive i).prob x y) : hammingDist x y ≤ 1 := by
  rcases heatBath_support (flip i) _ _ step with rfl|rfl
  · simp
  · rw [flip_distance]

theorem site_preserves [Fintype V] [DecidableEq V] (E : (V → Bool) → ℕ) {z : ℝ} (positive : 0<z)
    (i : V) (y : V → Bool) : (∑ x, z^(E x) * (site E positive i).prob x y) = z^(E y) :=
  heatBath_preserves _ (flip_twice i) _ _ y

/-- A fresh public site choice at each step, with arbitrary site probabilities. -/
structure Law (I : Type*) [Fintype I] where
  p : I → ℝ
  nonneg : ∀ i, 0≤p i
  total : ∑ i, p i = 1

def mixture [Fintype I] [Fintype α] (law : Law I) (family : I → Kernel α) : Kernel α where
  prob x y := ∑ i, law.p i * (family i).prob x y
  nonneg x y := Finset.sum_nonneg fun i _ => mul_nonneg (law.nonneg i) ((family i).nonneg x y)
  total x := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,Kernel.total,mul_one,law.total]

theorem mixture_support [Fintype I] [Fintype α] (law : Law I) (family : I → Kernel α) (adj : α → α → Prop)
    (localMove : ∀ i x y, 0<(family i).prob x y → adj x y) {x y : α}
    (step : 0<(mixture law family).prob x y) : adj x y := by
  by_contra no
  have zero (i : I) : (family i).prob x y = 0 := le_antisymm (le_of_not_gt fun h => no (localMove i x y h)) ((family i).nonneg _ _)
  simp [mixture,zero] at step

theorem mixture_preserves [Fintype I] [Fintype α] (law : Law I) (family : I → Kernel α) (w : α → ℝ)
    (each : ∀ i y, (∑ x, w x*(family i).prob x y) = w y) (y : α) :
    (∑ x, w x*(mixture law family).prob x y) = w y := by
  change (∑ x, w x*(∑ i, law.p i*(family i).prob x y)) = w y
  simp only [Finset.mul_sum,mul_left_comm (w _) (law.p _)]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,each,← Finset.sum_mul,law.total,one_mul]

def randomScan [Fintype V] [DecidableEq V] (E : (V → Bool) → ℕ) {z : ℝ} (positive : 0<z) (law : Law V) :=
  mixture law (site E positive)

theorem randomScan_support [Fintype V] [DecidableEq V] (E : (V → Bool) → ℕ) {z : ℝ} (positive : 0<z)
    (law : Law V) (x y : V → Bool) (step : 0<(randomScan E positive law).prob x y) : hammingDist x y ≤ 1 :=
  mixture_support law _ _ (site_support E positive) step

theorem randomScan_preserves [Fintype V] [DecidableEq V] (E : (V → Bool) → ℕ) {z : ℝ} (positive : 0<z)
    (law : Law V) (y : V → Bool) : (∑ x, z^(E x) * (randomScan E positive law).prob x y) = z^(E y) :=
  mixture_preserves law _ _ (site_preserves E positive) y

end

end PhysicalPnp.GibbsSingleSpin
