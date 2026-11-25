import PhysicalPnp.RobustBoundaryStokes
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

/-! A nowhere-zero continuous field on a compact three-dimensional chart has
zero cubical charge at every sufficiently fine regular subdivision. The mesh
size depends on the field. No promised modulus for an adversarial perturbation
is needed. -/
namespace PhysicalPnp.RobustBoundary
open Set Metric
open scoped unitInterval BigOperators

abbrev Point := I × I × I
abbrev Field := Point → Fin 3 → ℝ

noncomputable def signBit (v : ℝ) : ℤ := if 0 < v then 1 else 0

noncomputable def coord (n i : ℕ) : I :=
  ⟨min ((i : ℝ) / n) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩

@[simp] theorem coord_zero (n : ℕ) : coord n 0 = 0 := by
  apply Subtype.ext
  simp [coord]

@[simp] theorem coord_end {n : ℕ} (hn : 0 < n) : coord n n = 1 := by
  apply Subtype.ext
  have nz : (n:ℝ) ≠ 0 := by positivity
  simp [coord,nz]

def vertex (u v h : I) : Point := (u,v,h)

noncomputable def sample (g : Field) (n : ℕ) : Grid :=
  fun i j k h => signBit (g (vertex (coord n i) (coord n j) (coord n k)) h)

private theorem axis_dist (n i : ℕ) (b : Bool) (hi : i<n) :
    dist (coord n (i+b.toNat)) (coord n i) ≤ 1/(n:ℝ) := by
  have hn : (0:ℝ)<n := by exact_mod_cast (Nat.zero_lt_of_lt hi)
  have h₀ : (i:ℝ)/n ≤ 1 := (div_le_one hn).2 (by exact_mod_cast hi.le)
  have h₁ : ((i:ℝ)+1)/n ≤ 1 := (div_le_one hn).2 (by exact_mod_cast hi)
  cases b
  · simp only [Bool.toNat_false,Nat.add_zero,dist_self]
    positivity
  · simp only [Bool.toNat_true,Subtype.dist_eq,Real.dist_eq,coord,Nat.cast_add,Nat.cast_one,
      min_eq_left h₀,min_eq_left h₁]
    rw [add_div,add_sub_cancel_left,abs_of_nonneg (by positivity : 0 ≤ 1/(n:ℝ))]

private theorem near_corner (n i j k : ℕ) (hi : i<n) (hj : j<n) (hk : k<n) (a b c : Bool) :
    dist (vertex (coord n (i+a.toNat)) (coord n (j+b.toNat)) (coord n (k+c.toNat)))
      (vertex (coord n i) (coord n j) (coord n k)) ≤ 1/(n:ℝ) := by
  simp only [vertex,Prod.dist_eq,max_le_iff]
  exact ⟨axis_dist n i a hi,axis_dist n j b hj,axis_dist n k c hk⟩

private def signRegion (g : Field) (k : Fin 3 × Bool) : Set Point :=
  {p | if k.2 then 0<g p k.1 else g p k.1<0}

/-- Under a nonvanishing field, every sufficiently small sampled cube has a
single coordinate with a constant strict sign at every corner. -/
theorem fine_zero (g : Field) (continuous : ∀ k, Continuous (fun x => g x k))
    (nonzero : ∀ x, g x ≠ 0) :
    ∃ δ > (0:ℝ), ∀ n : ℕ, 1/(n:ℝ)<δ → box (sample g n) n n n = 0 := by
  have opens (k : Fin 3 × Bool) : IsOpen (signRegion g k) := by
    rcases k with ⟨k,s⟩
    cases s
    · exact isOpen_lt (continuous k) continuous_const
    · exact isOpen_lt continuous_const (continuous k)
  have cover : (univ : Set Point) ⊆ ⋃ k, signRegion g k := by
    intro x _
    obtain ⟨i,hi⟩ : ∃ i, g x i ≠ 0 := by
      by_contra h
      apply nonzero x
      funext i
      exact not_ne_iff.mp (fun hn => h ⟨i,hn⟩)
    rcases lt_or_gt_of_ne hi with neg | pos
    · exact mem_iUnion.mpr ⟨(i,false),neg⟩
    · exact mem_iUnion.mpr ⟨(i,true),pos⟩
  obtain ⟨δ,hδ,balls⟩ := lebesgue_number_lemma_of_metric isCompact_univ opens cover
  refine ⟨δ,hδ,fun n small => ?_⟩
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  apply Finset.sum_eq_zero
  intro k hk
  obtain ⟨⟨t,s⟩,hs⟩ := balls (vertex (coord n i) (coord n j) (coord n k)) (mem_univ _)
  have same (a b c : Bool) := hs (lt_of_le_of_lt (near_corner n i j k (Finset.mem_range.mp hi)
    (Finset.mem_range.mp hj) (Finset.mem_range.mp hk) a b c) small)
  apply cube_zero_of_constant _ t (if s then 1 else 0)
  intro a b c
  cases s
  · exact if_neg (not_lt.mpr (le_of_lt (same a b c)))
  · exact if_pos (same a b c)

/-- The compactness conclusion also holds simultaneously on any finite
collection of compatible or incompatible charts. -/
theorem common_fine_zero {E : Type*} [Fintype E] (g : E → Field)
    (continuous : ∀ e k, Continuous (fun p => g e p k)) (nonzero : ∀ e p, g e p ≠ 0) :
    ∃ n, 0<n ∧ ∀ e, box (sample (g e) n) n n n = 0 := by
  classical
  choose δ pos vanish using fun e => fine_zero (g e) (continuous e) (nonzero e)
  choose threshold above using fun e => exists_nat_gt (1/δ e)
  let n := Finset.univ.sup threshold + 1
  have hn : 0<n := Nat.zero_lt_succ _
  refine ⟨n,hn,fun e => vanish e n ?_⟩
  have nb : (threshold e : ℝ) ≤ n := by
    exact_mod_cast ((Finset.le_sup (f:=threshold) (Finset.mem_univ e)).trans (Nat.le_succ _))
  have δn := (div_lt_iff₀ (pos e)).mp ((above e).trans_le nb)
  rw [div_lt_iff₀ (by exact_mod_cast hn : 0 < (n:ℝ))]
  linarith

end PhysicalPnp.RobustBoundary
