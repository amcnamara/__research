import PhysicalPnp.RobustBoundaryContinuity
import PhysicalPnp.RobustBoundaryWalls

/-! A finite collection of cone sectors crossed with a height interval. The
angular ends are glued according to a permutation and each sector's angular
coordinate collapses on the central axis. An adversarial perturbation is a
single continuous function on this quotient, including all identified points. -/
namespace PhysicalPnp.RobustBoundary
open scoped unitInterval BigOperators

inductive Glue {E : Type*} (next : Equiv.Perm E) : E × Point → E × Point → Prop
  | axis (e : E) (u v z : I) : Glue next (e,vertex u 0 z) (e,vertex v 0 z)
  | seam (e : E) (r z : I) : Glue next (e,vertex 1 r z) (next e,vertex 0 r z)

abbrev Fan {E : Type*} (next : Equiv.Perm E) := Quot (Glue next)
def chart {E : Type*} (next : Equiv.Perm E) (e : E) (p : Point) : Fan next :=
  Quot.mk _ (e,p)

theorem chart_continuous {E : Type*} [TopologicalSpace E] (next : Equiv.Perm E) (e : E) :
    Continuous (chart next e) := continuous_quot_mk.comp (continuous_const.prodMk continuous_id)

theorem chart_axis {E : Type*} (next : Equiv.Perm E) (e : E) (u v z : I) :
    chart next e (vertex u 0 z) = chart next e (vertex v 0 z) :=
  Quot.sound (.axis e u v z)

theorem chart_seam {E : Type*} (next : Equiv.Perm E) (e : E) (r z : I) :
    chart next e (vertex 1 r z) = chart next (next e) (vertex 0 r z) :=
  Quot.sound (.seam e r z)

def Robust {X : Type*} [TopologicalSpace X] (f : X → Fin 3 → ℝ) (α : ℝ) : Prop :=
  ∀ g : X → Fin 3 → ℝ, Continuous g → (∀ p i, |g p i-f p i|≤α) → ∃ p,g p=0

def signed (b : Bool) : ℝ := if b then 1 else -1

/-- A vertical edge fixes the first coordinate on the exposed square wall and
fixes the second coordinate at its two ends. All sign constraints have unit
margin. A horizontal edge fixes just the second coordinate. -/
def Edge.WallValues (e : Edge) (v : I → I → Fin 3 → ℝ) : Prop :=
  match e with
  | .horizontal b => ∀ u z, v u z 1 = signed b
  | .vertical b l r => (∀ u z, v u z 0 = signed b) ∧
      (∀ z, v 0 z 1 = signed l) ∧ (∀ z, v 1 z 1 = signed r)

theorem signBit_preserved (a v : ℝ) (b : Bool) (margin : |a-v|≤1/2) (value : v=signed b) :
    signBit a=digit b := by
  subst v
  cases b <;> simp [signed,abs_le] at margin
  · exact if_neg (by linarith)
  · exact if_pos (by linarith)

/-- The integer sum on the exposed square walls forces a zero of every
continuous perturbation at uniform coordinate error at most one half. -/
theorem robust_of_charge {E : Type*} [Fintype E] [TopologicalSpace E] (next : Equiv.Perm E)
    (edges : E → Edge) (f : Fan next → Fin 3 → ℝ)
    (wall : ∀ e, (edges e).WallValues (fun u z => f (chart next e (vertex u 1 z))))
    (bottom : ∀ e u r, f (chart next e (vertex u r 0)) 2 = -1)
    (top : ∀ e u r, f (chart next e (vertex u r 1)) 2 = 1)
    (degree : (∑ e, (edges e).charge) ≠ 0) : Robust f (1/2) := by
  classical
  intro g cont near
  by_contra! nozero
  let q (e : E) := g ∘ chart next e
  obtain ⟨n,hn,zero⟩ := common_fine_zero q
    (fun e i => (continuous_apply i).comp (cont.comp (chart_continuous next e)))
    (fun e p => nozero _)
  let p (e : E) := sample (q e) n
  have ax (e) (i k : ℕ) : p e i 0 k = p e 0 0 k := by
    funext s
    simp only [p,sample,q,coord_zero,Function.comp_apply]
    rw [chart_axis next e (coord n i) 0]
  have lo (e) (i j : ℕ) : p e i j 0 2 = 0 := by
    simp only [p,sample,coord_zero,q,Function.comp_apply]
    exact signBit_preserved _ _ false (near _ _) (bottom _ _ _)
  have hi (e) (i j : ℕ) : p e i j n 2 = 1 := by
    simp only [p,sample,coord_end hn,q,Function.comp_apply]
    exact signBit_preserved _ _ true (near _ _) (top _ _ _)
  have guide (e) : (edges e).Guard (fun i k => p e i n k) n := by
    have hw := wall e
    cases h : edges e with
    | horizontal b =>
      rw [h] at hw
      intro i k
      simp only [p,sample,coord_end hn,q,Function.comp_apply]
      exact signBit_preserved _ _ b (near _ _) (hw _ _)
    | vertical b l r =>
      rw [h] at hw
      refine ⟨fun i k => ?_, fun k => ?_, fun k => ?_⟩ <;>
        simp only [p,sample,coord_zero,coord_end hn,q,Function.comp_apply]
      · exact signBit_preserved _ _ b (near _ _) (hw.1 _ _)
      · exact signBit_preserved _ _ l (near _ _) (hw.2.1 _)
      · exact signBit_preserved _ _ r (near _ _) (hw.2.2 _)
  have ends (e) : side (p e) n n = side (p (next e)) 0 n := by
    unfold side
    congr 1
    funext i j s
    simp only [p,sample,q,coord_end hn,coord_zero,Function.comp_apply]
    rw [chart_seam]
  have each (e) : (edges e).charge = side (p (next e)) 0 n - side (p e) 0 n := by
    have eqn := prism (p e) n (ax e) (lo e) (hi e)
    rw [guarded_charge (edges e) _ n (guide e) (fun i => lo e i n) (fun i => hi e i n), ends,
      show box (p e) n n n=0 from zero e] at eqn
    omega
  apply degree
  simp_rw [each,Finset.sum_sub_distrib]
  rw [Equiv.sum_comp next (fun e => side (p e) 0 n),sub_self]

end PhysicalPnp.RobustBoundary
