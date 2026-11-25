import PhysicalPnp.RobustBoundaryTurns

/-! A constructive continuous escape from a balanced trace. The angular
parameter has a single-valued real lift exactly when the algebraic sum of the
turns closes. Only the collar of radius one quarter is modified. -/
namespace PhysicalPnp.RobustBoundary.Turns
open scoped unitInterval BigOperators

def running (d : Fin (m+1) → Bool) (t : ℕ) : ℤ :=
  ∑ j ∈ Finset.range t, if h : j<m+1 then direction (d ⟨j,h⟩) else 0

theorem running_step (d : Fin (m+1) → Bool) (i : Fin (m+1)) :
    running d (i.val+1)=running d i.val+direction (d i) := by
  simp [running,Finset.sum_range_succ,i.isLt]

theorem running_end (d : Fin (m+1) → Bool) : running d (m+1)=degree d :=
  (Finset.sum_fin_eq_sum_range (fun i => direction (d i))).symm

private theorem closed_step (d : Fin (m+1) → Bool) (h : degree d=0) (i : Fin (m+1)) :
    running d (i+1).val=running d i.val+direction (d i) := by
  rw [Fin.val_add_one, ← running_step]
  split_ifs with last
  · subst i
    rw [Fin.val_last,running_end,h]
    simp [running]
  · rfl

def lifted (d : Fin (m+1) → Bool) (e : Sector m) (u : ℝ) : ℝ :=
  (running d e.1.val:ℝ)*4+angle (d e.1) e.2 u

private theorem lifted_seam (d : Fin (m+1) → Bool) (h : degree d=0) (e : Sector m) :
    lifted d e 1=lifted d (next m e) 0 := by
  rcases e with ⟨i,j⟩
  fin_cases j <;> simp +decide [lifted,next,angle,closed_step d h] <;>
    split_ifs <;> (try simp_all [direction]) <;> ring_nf <;> rfl

private noncomputable def rad (t : ℝ) := max t (1/4)
private def inside (t : ℝ) := min (4*t) 1

noncomputable def filled (d : Fin (m+1) → Bool) (e : Sector m) (p : Point) : Fin 3 → ℝ :=
  let w := Square.path (inside p.2.1 * lifted d e p.1)
  vector (rad p.2.1*w.1) (rad p.2.1*w.2) (2*(p.2.2:ℝ)-1)

private theorem fill_glued (d : Fin (m+1) → Bool) (balanced : degree d=0) :
    ∀ a b, Glue (next m) a b → filled d a.1 a.2=filled d b.1 b.2 := by
  rintro _ _ (⟨e,u,v,z⟩|⟨e,r,z⟩)
  · norm_num [filled,vertex,inside]
  · simp only [filled,vertex,axis_zero,axis_one,lifted_seam d balanced]

noncomputable def escape (d : Fin (m+1) → Bool) (h : degree d=0) : Fan (next m) → Fin 3 → ℝ :=
  Quot.lift (fun p => filled d p.1 p.2) (fill_glued d h)

theorem escape_continuous (d : Fin (m+1) → Bool) (h : degree d=0) : Continuous (escape d h) := by
  apply continuous_quot_lift
  apply continuous_prod_of_discrete_left.mpr
  intro e
  have ang : Continuous (fun p : Point => lifted d e p.1) := by
    cases hd : d e.1 <;> simp [lifted,angle,hd] <;> fun_prop
  have si : Continuous (fun p : Point => inside p.2.1) := by unfold inside; fun_prop
  have rr : Continuous (fun p : Point => rad p.2.1) := by unfold rad; fun_prop
  have xy := Square.continuous_path.comp (si.mul ang)
  apply continuous_vector (rr.mul xy.fst) (rr.mul xy.snd)
  fun_prop

private theorem collar {r a b : ℝ} (hr : 0≤r) (hs : r≤1/4) (ha : |a|≤1) (hb : |b|≤1) :
    |rad r*a-r*b|≤1/2 := by
  calc
    _ ≤ |rad r*a| + |r*b| := abs_sub _ _
    _ = 1/4*|a| + r*|b| := by
      simp only [abs_mul,rad,max_eq_right hs,abs_of_nonneg hr,abs_of_nonneg (by norm_num : 0≤(1/4:ℝ))]
    _ ≤ 1/4*1+r*1 := add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num)) (mul_le_mul_of_nonneg_left hb hr)
    _ ≤ _ := by linarith

theorem escape_near (d : Fin (m+1) → Bool) (h : degree d=0) :
    ∀ p i, |escape d h p i-field d p i|≤1/2 := by
  intro p i
  induction p using Quot.inductionOn with
  | _ a =>
    rcases a with ⟨e,p⟩
    change |filled d e p i-sectorField d e p i|≤1/2
    by_cases outside : 1/4≤(p.2.1:ℝ)
    · have fac : inside p.2.1=1 := min_eq_right (by linarith)
      have rd : rad p.2.1=p.2.1 := max_eq_left outside
      simp only [filled,sectorField,fac,rd,one_mul,lifted,Square.shift,sub_self,abs_zero]
      norm_num
    · have hs := le_of_not_ge outside
      have A := Square.boundary (inside p.2.1*lifted d e p.1)
      have B := Square.boundary (angle (d e.1) e.2 p.1)
      by_cases hx : i=0
      · simpa [filled,sectorField,vector,hx] using collar p.2.1.2.1 hs A.1 B.1
      by_cases hy : i=1
      · simpa [filled,sectorField,vector,hx,hy] using collar p.2.1.2.1 hs A.2.1 B.2.1
      · norm_num [filled,sectorField,vector,hx,hy]

theorem escape_nonzero (d : Fin (m+1) → Bool) (h : degree d=0) : ∀ p, escape d h p ≠ 0 := by
  intro p
  induction p using Quot.inductionOn with
  | _ a =>
    rcases a with ⟨e,p⟩
    change filled d e p ≠ 0
    intro zero
    have x := congrFun zero 0
    have y := congrFun zero 1
    have pos : 0<rad (p.2.1:ℝ) := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) (le_max_right _ _)
    simp [filled,vector,mul_eq_zero,pos.ne'] at x y
    obtain hx|hy := (Square.boundary (inside p.2.1*lifted d e p.1)).2.2
    · simp [x] at hx
    · simp [y] at hy

theorem robust_iff (d : Fin (m+1) → Bool) : Robust (field d) (1/2) ↔ degree d≠0 := by
  refine ⟨fun yes h => ?_,robust_of_degree d⟩
  obtain ⟨p,hp⟩ := yes (escape d h) (escape_continuous d h) (escape_near d h)
  exact escape_nonzero d h p hp

end PhysicalPnp.RobustBoundary.Turns
