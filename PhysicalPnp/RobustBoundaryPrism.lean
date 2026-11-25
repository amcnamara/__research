import PhysicalPnp.RobustBoundaryMesh

/-! Geometric realization of a sector as the ordinary closed unit triangle
times a unit interval. The cylindrical parametrization collapses its angular
coordinate precisely along the zero-radius edge. -/
namespace PhysicalPnp.RobustBoundary.Prism
open scoped unitInterval

abbrev Triangle := {p : ℝ × ℝ // 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ 1}
abbrev Standard := Triangle × I

inductive Axis : Point → Point → Prop
  | glue (u v z : I) : Axis (vertex u 0 z) (vertex v 0 z)

abbrev Collapsed := Quot Axis

def bary (p : Point) : Standard :=
  (⟨((p.2.1:ℝ)*(1-(p.1:ℝ)), (p.2.1:ℝ)*p.1),
    mul_nonneg p.2.1.2.1 (sub_nonneg.mpr p.1.2.2), mul_nonneg p.2.1.2.1 p.1.2.1,
    by
      change (p.2.1:ℝ)*(1-(p.1:ℝ))+(p.2.1:ℝ)*p.1≤1
      calc _ = (p.2.1:ℝ) := by ring
           _ ≤ _ := p.2.1.2.2⟩,p.2.2)

private theorem bary_glue : ∀ p q,Axis p q → bary p=bary q := by
  rintro _ _ ⟨u,v,z⟩
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  simp [bary,vertex]

def realize : Collapsed → Standard := Quot.lift bary bary_glue

theorem continuous_realize : Continuous realize := by
  apply continuous_quot_lift
  unfold bary
  exact (Continuous.subtype_mk (by fun_prop) _).prodMk (by fun_prop)

theorem onto : Function.Surjective realize := by
  rintro ⟨⟨⟨a,b⟩,ha,hb,ht⟩,z⟩
  let r : I := ⟨a+b,add_nonneg ha hb,ht⟩
  by_cases h : a+b=0
  · have az : a=0 := by linarith
    have bz : b=0 := by linarith
    exact ⟨Quot.mk _ (vertex 0 r z),by
      refine Prod.ext ?_ rfl
      apply Subtype.ext
      simp [realize,bary,vertex,r,az,bz]⟩
  · have pos : 0<a+b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h)
    let u : I := ⟨b/(a+b),div_nonneg hb pos.le,(div_le_one pos).2 (by linarith)⟩
    refine ⟨Quot.mk _ (vertex u r z),Prod.ext ?_ rfl⟩
    apply Subtype.ext
    apply Prod.ext <;> simp only [realize,bary,vertex,r,u] <;> field_simp

theorem one_to_one : Function.Injective realize := by
  intro a b
  induction a using Quot.inductionOn with | _ p =>
  induction b using Quot.inductionOn with | _ q =>
  rintro eq
  have x := congrArg (fun t : Standard => t.1.1.1) eq
  have y := congrArg (fun t : Standard => t.1.1.2) eq
  have z := congrArg Prod.snd eq
  change (p.2.1:ℝ)*(1-(p.1:ℝ))=(q.2.1:ℝ)*(1-(q.1:ℝ)) at x
  change (p.2.1:ℝ)*(p.1:ℝ)=(q.2.1:ℝ)*(q.1:ℝ) at y
  change p.2.2=q.2.2 at z
  have rad : p.2.1=q.2.1 := Subtype.ext (by linarith only [x,y])
  by_cases zero : p.2.1=0
  · have zero' := rad.symm.trans zero
    apply Quot.sound
    change Axis (vertex p.1 p.2.1 p.2.2) (vertex q.1 q.2.1 q.2.2)
    rw [zero,zero',z]
    exact Axis.glue _ _ _
  · have nz : (p.2.1:ℝ)≠0 := fun h => zero (Subtype.ext h)
    rw [←rad] at y
    have ang : p.1=q.1 := Subtype.ext (mul_left_cancel₀ nz y)
    exact congrArg (Quot.mk _) (Prod.ext ang (Prod.ext rad z))

/-- The finite sector is homeomorphic to a convex triangular prism. -/
noncomputable def homeo : Collapsed ≃ₜ Standard :=
  Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective realize ⟨one_to_one,onto⟩) continuous_realize

/-- The three-component function on a standard prism is affine in its three
Euclidean coordinates, with the integer vertex data from the emitted file. -/
def affine (s : Bool) (j : Fin 4) (q : Standard) : Fin 3 → ℝ :=
  let a := Turns.firstCorner s j
  let b := Turns.lastCorner s j
  Turns.vector (q.1.1.1*a.1+q.1.1.2*b.1) (q.1.1.1*a.2+q.1.1.2*b.2) (2*(q.2:ℝ)-1)

theorem chart_eq (d : Fin (m+1) → Bool) (e : Turns.Sector m) (p : Point) :
    Turns.field d (chart (Turns.next m) e p) = affine (d e.1) e.2 (homeo (Quot.mk _ p)) :=
  Turns.affine_prism d e p.1 p.2.1 p.2.2

end PhysicalPnp.RobustBoundary.Prism
