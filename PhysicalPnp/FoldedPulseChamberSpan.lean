import PhysicalPnp.FoldedPulseChamberSpanModes

/-! Finite real superpositions of the normalized quartic modes on satisfying
chambers. Pointwise exclusivity of both the modes and their derivatives
eliminates every cross term, including for coefficients of arbitrary sign. -/
namespace PhysicalPnp.FoldedSAT.Pulse.ChamberSpan

open MeasureTheory
open RobustWitness (Formula)
open UnitIntervalKinetic (energy)
noncomputable section

def wave (F : Formula n) (a : Model F→ℝ) (x : ℝ) := ∑s,a s*packet s.val x

def synthesis (F : Formula n) : (Model F→ℝ) →ₗ[ℝ] (ℝ→ℝ) where
  toFun:=wave F
  map_add' a b:=by ext x;simp [wave,add_mul,Finset.sum_add_distrib]
  map_smul' r a:=by ext x;simp [wave,smul_eq_mul,mul_assoc,Finset.mul_sum]

theorem smooth (F : Formula n) (a : Model F→ℝ) : ContDiff ℝ 1 (wave F a) :=
  ContDiff.sum (fun i _=>contDiff_const.mul (packet_smooth i.val))

theorem derivative (F : Formula n) (a : Model F→ℝ) (x : ℝ) :
    deriv (wave F a) x=∑s,a s*deriv (packet s.val) x :=
  (HasDerivAt.sum (fun (s : Model F) _=>((packet_smooth s.val).differentiable le_rfl x).hasDerivAt.const_mul (a s))).deriv

private theorem diagonal {I : Type*} [Fintype I] (f : I→ℝ) (unique : ∀i j,f i≠0→f j≠0→i=j) :
    (∑i,f i)^2=∑i,(f i)^2 := by
  rw [pow_two,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum,Finset.sum_eq_single_of_mem i hi,pow_two]
  intro j _ ji
  by_contra h
  obtain ⟨nzI,nzJ⟩:=mul_ne_zero_iff.mp h
  exact ji (unique j i nzJ nzI)

private theorem weighted {I : Type*} [Fintype I] (a : I→ℝ) (h : I→ℝ→ℝ) (V : ℝ→ℝ)
    (ch : ∀i,Continuous (h i)) (cv : Continuous V)
    (unique : ∀i j x,h i x≠0→h j x≠0→i=j) :
    (∫x in (0:ℝ)..1,V x*‖∑i,a i*h i x‖^2)=∑i,(a i)^2*(∫x in (0:ℝ)..1,V x*‖h i x‖^2) := by
  have split (x : ℝ) : V x*‖∑i,a i*h i x‖^2=∑i,(a i)^2*(V x*‖h i x‖^2) := by
    simp only [Real.norm_eq_abs,sq_abs]
    rw [diagonal (fun i=>a i*h i x) (fun i j l r=>unique i j x (mul_ne_zero_iff.mp l).2 (mul_ne_zero_iff.mp r).2),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _;ring
  simp_rw [split]
  rw [intervalIntegral.integral_finset_sum (fun (i : I) _=>
    (continuous_const.mul (cv.mul ((ch i).norm.pow 2))).intervalIntegrable (μ:=volume) 0 1)]
  simp only [intervalIntegral.integral_const_mul]

theorem mass (F : Formula n) (a : Model F→ℝ) : (∫x in (0:ℝ)..1,‖wave F a x‖^2)=∑s,(a s)^2 := by
  have calc_:=weighted a (fun s=>packet s.val) (fun _=>1)
    (fun s=>(packet_smooth s.val).continuous) continuous_const (fun _ _ _ l r=>Subtype.ext (packet_unique l r))
  simpa only [wave,one_mul,packet_unit,mul_one] using calc_

theorem kinetic (F : Formula n) (a : Model F→ℝ) :
    energy (deriv (wave F a))=(48*16^n)*∑s,(a s)^2 := by
  have calc_:=weighted a (fun s=>deriv (packet s.val)) (fun _=>1)
    (fun s=>(packet_smooth s.val).continuous_deriv le_rfl) continuous_const
    (fun _ _ _ l r=>Subtype.ext (derivative_unique l r))
  simp only [one_mul] at calc_
  unfold energy
  simp_rw [derivative]
  rw [calc_]
  change (∑s,(a s)^2*energy (deriv (packet s.val)))=_
  simp only [packet_energy,←Finset.sum_mul]
  ring

theorem coupling (F : Formula n) (a : Model F→ℝ) :
    Pulse.coupling F (wave F a)=(449/512)*∑s,(a s)^2 := by
  have calc_:=weighted a (fun s=>packet s.val) (value F)
    (fun s=>(packet_smooth s.val).continuous) (continuous_value F) (fun _ _ _ l r=>Subtype.ext (packet_unique l r))
  change Pulse.coupling F (wave F a) = ∑s,(a s)^2*Pulse.coupling F (packet s.val) at calc_
  rw [calc_]
  simp only [packet_coupling,←Finset.sum_mul]
  ring

theorem coefficient_pos (F : Formula n) (a : Model F→ℝ) (ne : a≠0) : 0<∑s,(a s)^2 := by
  have exists_ : ∃s,a s≠0:=by by_contra! hz;exact ne (funext hz)
  obtain ⟨s,hs⟩:=exists_
  exact (sq_pos_of_ne_zero hs).trans_le (Finset.single_le_sum (f:=fun i=>(a i)^2)
    (fun i _=>sq_nonneg (a i)) (Finset.mem_univ s))

theorem injective (F : Formula n) : Function.Injective (synthesis F) := by
  intro a b equal
  by_contra ne
  have zero : wave F (a-b)=0 := by change synthesis F (a-b)=_;rw [map_sub,equal,sub_self]
  have size:=mass F (a-b)
  rw [zero] at size
  simp only [Pi.zero_apply,norm_zero,zero_pow (by decide : 2≠0),intervalIntegral.integral_zero] at size
  exact (coefficient_pos F (a-b) (sub_ne_zero.mpr ne)).ne' size.symm

/-- Dimension of the explicitly synthesized subspace of real functions. -/
theorem range_dimension (F : Formula n) : Module.finrank ℝ (LinearMap.range (synthesis F))=models F :=
  (LinearEquiv.ofInjective (synthesis F) (injective F)).finrank_eq.symm.trans
    (Module.finrank_fintype_fun_eq_card ℝ)

private theorem scaled (n : ℕ) (w : ℝ) : (1/128:ℝ)/16^n*((48*16^n)*w)=3/8*w := by
  have nz : (16:ℝ)^n≠0:=by positivity
  field_simp
  ring

/-- The quadratic form shifted by one half is negative on every nonzero
coefficient vector, with exactly the same margin throughout the span. -/
theorem shifted (F : Formula n) (a : Model F→ℝ) :
    1/(128*16^n : ℝ)*energy (deriv (wave F a))-Pulse.coupling F (wave F a)+
      (1/2)*(∫x in (0:ℝ)..1,‖wave F a x‖^2)=(-1/512)*∑s,(a s)^2 := by
  rw [kinetic,coupling,mass,←div_div,scaled]
  ring

theorem strict (F : Formula n) (a : Model F→ℝ) (ne : a≠0) :
    (1/128:ℝ)/16^n*energy (deriv (wave F a)) <
      ∫x in (0:ℝ)..1,(value F x-1/2)*‖wave F a x‖^2 := by
  have cd:=(smooth F a).continuous.norm.pow 2
  have distribute (x : ℝ) : (value F x-1/2)*‖wave F a x‖^2=value F x*‖wave F a x‖^2-(1/2)*‖wave F a x‖^2 := sub_mul ..
  simp_rw [distribute]
  rw [intervalIntegral.integral_sub (((continuous_value F).mul cd).intervalIntegrable ..) ((cd.intervalIntegrable ..).const_mul _),
    intervalIntegral.integral_const_mul,mass,kinetic,scaled]
  change (3/8:ℝ)*(∑s,(a s)^2)<Pulse.coupling F (wave F a)-(1/2)*(∑s,(a s)^2)
  rw [coupling]
  linarith only [coefficient_pos F a ne]

theorem range_strict (F : Formula n) {ψ : ℝ→ℝ} (inRange : ψ∈(LinearMap.range (synthesis F))) (ne : ψ≠0) :
    (1/128:ℝ)/16^n*energy (deriv ψ) < ∫x in (0:ℝ)..1,(value F x-1/2)*‖ψ x‖^2 := by
  obtain ⟨a,rfl⟩:=inRange
  apply strict F a
  rintro rfl
  exact ne (map_zero _)

end
end PhysicalPnp.FoldedSAT.Pulse.ChamberSpan
