import Mathlib.Topology.Instances.AddCircle
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

/-! The boundary of a rational square, parameterized by a periodic,
piecewise-linear map with period four. Its real lift supplies a zero-free
filling when the total angular increment vanishes. -/
namespace PhysicalPnp.RobustBoundary.Square
open Set
open scoped unitInterval

def segment (j : Fin 4) (u : ℝ) : ℝ × ℝ :=
  match j with
  | 0 => (1,2*u-1)
  | 1 => (1-2*u,1)
  | 2 => (-1,1-2*u)
  | 3 => (2*u-1,-1)

private def ramp (t : ℝ) := max 0 (min 1 t)

private theorem ramp_lo {t : ℝ} (h : t≤0) : ramp t=0 := max_eq_left (le_trans (min_le_right _ _) h)
private theorem ramp_hi {t : ℝ} (h : 1≤t) : ramp t=1 := by simp [ramp,min_eq_left h]
private theorem ramp_mid {t : ℝ} (h : 0≤t) (h' : t≤1) : ramp t=t := by simp [ramp,min_eq_right h',max_eq_right h]

private def base (t : ℝ) : ℝ × ℝ :=
  (1-2*ramp (t-1)+2*ramp (t-3),-1+2*ramp t-2*ramp (t-2))

private theorem base_cont : Continuous base := by unfold base ramp; fun_prop

private theorem base_ends : base 0=base 4 := by norm_num [base,ramp]

private theorem base_segment (j : Fin 4) (u : I) : base (j.val+(u:ℝ))=segment j u := by
  obtain ⟨u,lo,hi⟩ := u
  have a := ramp_lo (by linarith : -1+u≤0)
  have b := ramp_lo (by linarith : -2+u≤0)
  have c := ramp_lo (by linarith : -3+u≤0)
  have d := ramp_mid lo hi
  have e := ramp_hi (by linarith : 1≤1+u)
  have f := ramp_hi (by linarith : 1≤2+u)
  have g := ramp_hi (by linarith : 1≤3+u)
  fin_cases j <;> apply Prod.ext <;> norm_num [base,segment] <;> ring_nf <;>
    simp only [a,b,c,d,e,f,g] <;> ring

private instance : Fact (0<(4:ℝ)) := ⟨by norm_num⟩

noncomputable def path (t : ℝ) : ℝ × ℝ :=
  AddCircle.liftIco (4:ℝ) 0 base ((t : ℝ) : AddCircle (4:ℝ))

theorem continuous_path : Continuous path :=
  (AddCircle.liftIco_zero_continuous base_ends base_cont.continuousOn).comp (AddCircle.continuous_mk' _)

theorem period (t : ℝ) : path (t+4)=path t := by
  unfold path
  rw [AddCircle.coe_add_period]

theorem shift (a : ℤ) (t : ℝ) : path ((a:ℝ)*4+t)=path t := by
  unfold path
  rw [AddCircle.coe_add,← zsmul_eq_mul,AddCircle.coe_zsmul,AddCircle.coe_period,smul_zero,zero_add]

theorem on_segment (j : Fin 4) (u : I) : path (j.val+(u:ℝ))=segment j u := by
  let t := (j.val:ℝ)+(u:ℝ)
  have lo : 0≤t := add_nonneg (by positivity) u.2.1
  have hi : t≤4 := by
    have hj : (j.val:ℝ)≤3 := by exact_mod_cast (show j.val≤3 by omega)
    dsimp [t]; linarith [u.2.2]
  have eqn : path t=base t := by
    rcases lt_or_eq_of_le hi with lt|eq
    · exact AddCircle.liftIco_zero_coe_apply ⟨lo,lt⟩
    · rw [eq,show path 4=path 0 by simpa only [zero_add] using period 0,← base_ends]
      exact AddCircle.liftIco_zero_coe_apply ⟨le_rfl, by norm_num⟩
  exact eqn.trans (base_segment j u)

private theorem part {t : ℝ} (lo : 0≤t) (hi : t≤4) : ∃ j : Fin 4, ∃ u : I,t=j.val+(u:ℝ) := by
  by_cases a : t≤1
  · exact ⟨0,⟨t,lo,a⟩,by simp⟩
  by_cases b : t≤2
  · exact ⟨1,⟨t-1,by linarith,by linarith⟩,by norm_num⟩
  by_cases c : t≤3
  · exact ⟨2,⟨t-2,by linarith,by linarith⟩,by norm_num⟩
  · exact ⟨3,⟨t-3,by linarith,by linarith⟩,by change t = 3 + (t-3); ring⟩

/-- Every parameter names the boundary of the square, including parameters
outside one period. -/
theorem boundary (t : ℝ) : |(path t).1|≤1 ∧ |(path t).2|≤1 ∧
    (|(path t).1|=1 ∨ |(path t).2|=1) := by
  obtain ⟨b,hb,eq⟩ := AddCircle.eq_coe_Ico ((t:ℝ) : AddCircle (4:ℝ))
  obtain ⟨j,u,hj⟩ := part hb.1 hb.2.le
  have eq' : path t=path b := congrArg (AddCircle.liftIco (4:ℝ) 0 base) eq.symm
  rw [eq',hj,on_segment]
  have lo := u.2.1
  have hi := u.2.2
  fin_cases j <;> norm_num [segment,abs_le] <;> constructor <;> linarith

end PhysicalPnp.RobustBoundary.Square
