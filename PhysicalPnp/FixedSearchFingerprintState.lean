import PhysicalPnp.PinHashSearch
import PhysicalPnp.QuantumReadout

/-! A coherent polynomial-evaluation fingerprint and its actual rank-one
projective measurement when the receiver knows the second name. The uniform
position register and ideal coordinate permutations are physical inputs here.
For the historical codeword-superposition construction and its distinct
simultaneous-message comparison, see Buhrman, Cleve, Watrous and de Wolf,
*Quantum Fingerprinting*, <https://arxiv.org/abs/quant-ph/0102001>. -/
namespace PhysicalPnp.FixedSearchFingerprint

open scoped InnerProductSpace

abbrev Index (q : ℕ) := ZMod q × ZMod q
abbrev Space (q : ℕ) := EuclideanSpace ℂ (Index q)

variable {q : ℕ} [NeZero q]

noncomputable section

def graphVector (f : ZMod q→ZMod q) : Space q :=
  (WithLp.equiv 2 _).symm (fun p : Index q=>if p.2=f p.1 then 1 else 0)

omit [NeZero q] in
@[simp] theorem graphVector_at (f : ZMod q→ZMod q) (z v : ZMod q) :
    graphVector f (z,v)=if v=f z then 1 else 0 := rfl

def agreement (f g : ZMod q→ZMod q) := Finset.univ.filter (fun z=>f z=g z)

private theorem graph_overlap (f g : ZMod q→ZMod q) :
    ⟪graphVector f,graphVector g⟫_ℂ=((agreement f g).card:ℂ) := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  have atCell (z v : ZMod q) : ⟪graphVector f (z,v),graphVector g (z,v)⟫_ℂ=
      if v=f z then (if f z=g z then 1 else 0) else 0 := by
    by_cases h : v=f z
    · subst v; by_cases same : f z=g z <;> simp [same]
    · simp [h]
  simp_rw [atCell]
  simp [agreement,Finset.sum_boole]

def scale (q : ℕ) : ℂ := ((Real.sqrt (q:ℝ))⁻¹ : ℝ)

def state (f : ZMod q→ZMod q) : Space q := scale q • graphVector f

private theorem scale_sq (q : ℕ) : star (scale q)*scale q = (q:ℂ)⁻¹ := by
  have real : ((Real.sqrt (q:ℝ))⁻¹ : ℝ)*(Real.sqrt (q:ℝ))⁻¹=(q:ℝ)⁻¹ := by
    rw [←mul_inv_rev,←sq,Real.sq_sqrt (Nat.cast_nonneg q)]
  simpa [scale] using congrArg Complex.ofReal real

/-- The scalar product is precisely the fraction of agreeing evaluation positions. -/
theorem overlap (f g : ZMod q→ZMod q) :
    ⟪state f,state g⟫_ℂ=(((agreement f g).card:ℝ)/(q:ℝ):ℝ) := by
  simp only [state,inner_smul_left,inner_smul_right,graph_overlap,Complex.ofReal_div,Complex.ofReal_natCast]
  rw [←mul_assoc,mul_comm (scale q) ((starRingEnd ℂ) (scale q)),show (starRingEnd ℂ) (scale q)*scale q=(q:ℂ)⁻¹ from scale_sq q,div_eq_mul_inv,mul_comm]

@[simp] theorem normalized (f : ZMod q→ZMod q) : ‖state f‖=1 := by
  have hq : (q:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have sq : ‖state f‖^2=1 := by
    rw [←inner_self_eq_norm_sq (𝕜:=ℂ) (state f),overlap]
    simp [agreement,ZMod.card,hq]
  nlinarith only [sq,norm_nonneg (state f)]

/-- Reversible modular addition evaluates the name into a clean second register. -/
def shift (f : ZMod q→ZMod q) : Index q ≃ Index q where
  toFun p := (p.1,p.2+f p.1)
  invFun p := (p.1,p.2-f p.1)
  left_inv _ :=  Prod.ext rfl (add_sub_cancel_right ..)
  right_inv _ :=  Prod.ext rfl (sub_add_cancel ..)

def prepare (f : ZMod q→ZMod q) : Space q ≃ₗᵢ[ℂ] Space q :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (shift f)

theorem prepared (f : ZMod q→ZMod q) : prepare f (state (fun _=>0))=state f := by
  ext p
  rcases p with ⟨z,v⟩
  change scale q * (if v-f z=0 then (1:ℂ) else 0)=scale q*(if v=f z then 1 else 0)
  simp only [sub_eq_zero]

def receiver (g : ZMod q→ZMod q) := Submodule.span ℂ ({state g} : Set (Space q))

/-- The equality response is the Born probability of a genuine orthogonal projection. -/
def equalityProbability (f g : ZMod q→ZMod q) := QuantumReadout.yesProbability (receiver g) (state f)

theorem born (f g : ZMod q→ZMod q) : equalityProbability f g=(((agreement f g).card:ℝ)/(q:ℝ))^2 := by
  change ‖(receiver g).orthogonalProjection (state f)‖^2=_
  rw [←Submodule.norm_coe,show (((receiver g).orthogonalProjection (state f)):Space q)=⟪state g,state f⟫_ℂ • state g from
    Submodule.orthogonalProjection_unit_singleton ℂ (normalized g) (state f),norm_smul,normalized,mul_one,overlap]
  have flip : agreement g f=agreement f g := by ext z; simp [agreement,eq_comm]
  rw [flip,Complex.norm_of_nonneg (by positivity)]

end
end PhysicalPnp.FixedSearchFingerprint
