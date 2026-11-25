import PhysicalPnp.RobustGridSampler

/-! A piecewise-linear map of the three-cube with a single interior zero
which a continuous shift of any positive radius removes. Its exact rational
four-subdivision grid passes the root detector. -/
namespace PhysicalPnp.RobustGridSampler.Control

open CubeFaceZero (Cube Within Robust)

def touch (x : Cube 3) (i : Fin 3) : ℝ := if i=0 then |2*x.val i-1| else 2*x.val i-1

theorem lipschitz : LipschitzWith 2 touch := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  refine (dist_pi_le_iff (by positivity : (0:ℝ)≤(2:NNReal)*dist x y)).mpr (fun i=>?_)
  have site:=dist_le_pi_dist x.val y.val i
  change |x.val i-y.val i|≤dist x y at site
  have bound : |(2*x.val i-1)-(2*y.val i-1)|≤2*dist x y := by
    rw [show (2*x.val i-1)-(2*y.val i-1)=2*(x.val i-y.val i) by ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    linarith
  by_cases special:i=0
  · simpa [touch,special,Real.dist_eq] using (abs_abs_sub_abs_le_abs_sub (2*x.val i-1) (2*y.val i-1)).trans bound
  · simpa [touch,special,Real.dist_eq] using bound

noncomputable def middle : Cube 3 := ⟨fun _=>1/2,fun _=>by norm_num,fun _=>by norm_num⟩

theorem zero_iff (x : Cube 3) : touch x=0 ↔ x=middle := by
  constructor
  · intro h;apply Subtype.ext;funext i
    have e:=congrFun h i
    change x.val i=1/2
    by_cases special:i=0
    · subst i;simp [touch] at e;linarith
    · simp [touch,special] at e;linarith
  · rintro rfl;funext i;simp [touch,middle]

theorem removable (α : ℝ) (positive : 0<α) : ¬Robust α touch := by
  let g (x : Cube 3) (i : Fin 3):=touch x i+α
  have cont : Continuous g := continuous_pi (fun i=>((continuous_apply i).comp lipschitz.continuous).add continuous_const)
  have near : Within α g touch := by intro x i;simp [g,abs_of_pos positive]
  intro robust
  obtain ⟨x,h⟩:=robust g cont near
  have e:=congrFun h (0:Fin 3)
  change touch x 0+α=0 at e
  have hn : 0≤touch x 0:=by simp [touch]
  linarith

def exactGrid : Oracle 3 3 4 := fun q=>Vector.ofFn (fun i=>
  if i=0 then |2*coordinate q i-1| else 2*coordinate q i-1)

theorem accurate : Accurate (by decide : 0<4) touch exactGrid := by
  intro q i
  have h:=rational_point (by decide : 0<4) q i
  have val : (exactGrid q).get i = if i=0 then |2*coordinate q i-1| else 2*coordinate q i-1 := by
    change (Vector.ofFn _)[i.val]=_;simp
  rw [val]
  by_cases special:i=0
  · subst i;simp [touch,h]
  · simp [touch,special,h]

theorem detected : (find exactGrid).isSome=true :=
  finds_root (by decide) touch lipschitz (by norm_num) exactGrid accurate ⟨middle,(zero_iff _).mpr rfl⟩

end PhysicalPnp.RobustGridSampler.Control
