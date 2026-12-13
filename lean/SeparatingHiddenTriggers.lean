import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
The first layer visible to the covectors W.  R is the preceding layer.
The two hypotheses hr and wr are the actions of the square-zero ideals.
-/

namespace SeparatingHiddenTriggers

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
theorem layer_block (H R U : Submodule K V) (W : Submodule K (Module.Dual K V))
    (acts : ∀ f ∈ W, ∀ h ∈ H, ∀ v ∈ U, f v • h ∈ U)
    (sees : ∃ v ∈ U, ∃ f ∈ W, f v ≠ 0)
    (early : ∀ f ∈ W, ∀ v ∈ R, f v = 0)
    (hr : ∀ h ∈ H, (∀ f ∈ W, f h = 0) → ∀ f ∈ W, ∀ v ∈ U, f v • h ∈ R)
    (wr : ∀ f ∈ W, (∀ h ∈ H, f h = 0) → ∀ h ∈ H, ∀ v ∈ U, f v • h ∈ R)
    (nontriv : ∃ h ∈ H, ∃ f ∈ W, f h ≠ 0) :
    H ≤ U ∧ H ⊓ W.dualCoannihilator ≤ R ∧ U ≤ H ⊔ W.dualCoannihilator := by
  obtain ⟨v,hv,f,hf,hfv⟩ := sees
  obtain ⟨a,ha,g,hg,hga⟩ := nontriv
  refine ⟨fun h hh => (U.smul_mem_iff hfv).mp (acts f hf h hh v hv), ?_, ?_⟩
  · rintro h ⟨hh,he⟩
    exact (R.smul_mem_iff hfv).mp
      (hr h hh ((Submodule.mem_dualCoannihilator h).mp he) f hf v hv)
  · intro x hx
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ x).mp
    intro b hb
    have zz := (Submodule.mem_dualAnnihilator b).mp hb
    have be : b ∈ W.dualCoannihilator.dualAnnihilator :=
      (Submodule.mem_dualAnnihilator b).mpr fun y hy => zz y (Submodule.mem_sup.mpr ⟨0,H.zero_mem,y,hy,zero_add y⟩)
    rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at be
    have ha' := wr b be (fun y hy => zz y (Submodule.mem_sup.mpr ⟨y,hy,0,W.dualCoannihilator.zero_mem,add_zero y⟩)) a ha x hx
    exact Classical.byContradiction (fun hbx => hga (early g hg a ((R.smul_mem_iff hbx).mp ha')))

omit [FiniteDimensional K V] in
theorem lift_from_layer (H R : Submodule K V) (q f : Module.Dual K V)
    (B : Set (Module.End K V)) (kill : ∀ Y ∈ B, ∀ r ∈ R, Y r = 0)
    (stab : ∀ Y ∈ B, ∀ h ∈ H, Y h ∈ H)
    (maps : ∀ z ∈ H, f.smulRight z ∈ Submodule.span K B)
    (seen : ∃ z ∈ H, q z ≠ 0)
    {x h : V} (hx : f x ≠ 0) (hh : h ∈ H) (err : x-h ∈ R) :
    ∃ Y ∈ B, Y x ∈ H ∧ q (Y x) ≠ 0 := by
  have good (Y : Module.End K V) (hy : Y ∈ B) : Y x ∈ H := by
    have eq := kill Y hy (x-h) err
    rw [map_sub,sub_eq_zero] at eq
    exact eq.symm ▸ stab Y hy h hh
  by_contra no
  obtain ⟨z,hz,hq⟩ := seen
  let ev : Module.End K V →ₗ[K] V := LinearMap.applyₗ x
  have inc : Submodule.span K B ≤ LinearMap.ker (q.comp ev) := by
    apply Submodule.span_le.mpr
    intro Y hy
    change q (Y x) = 0
    by_contra ne
    exact no ⟨Y,hy,good Y hy,ne⟩
  have zero := inc (maps z hz)
  change q (f x • z) = 0 at zero
  rw [map_smul,smul_eq_mul] at zero
  exact mul_ne_zero hx hq zero

/- On the stationary direction space the section M distributes the affine
   output among the polar maps D. A hidden coordinate q reads the same
   scalar in all of these copies, even for a nonunique section. -/
omit [FiniteDimensional K V] in
theorem shared_label {ι T : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup T] [Module K T]
    (L : V →ₗ[K] T) (D : ι → V →ₗ[K] T) (M : ι → Module.End K V)
    (a : ι → K) (q : Module.Dual K V) (test : ι → Module.Dual K T)
    (section_eq : ∀ x, (∑ j, D j (M j x)) = L x)
    (polar : ∀ i j x, test i (D j x) = if i = j then q x else 0)
    (affine : ∀ i x, test i (L x) = a i * q x) :
    ∀ i, q.comp (M i) = a i • q := by
  intro i
  apply LinearMap.ext
  intro x
  change q (M i x) = a i * q x
  have h := congrArg (test i) (section_eq x)
  simpa [map_sum, polar, affine] using h

#print axioms shared_label
#print axioms layer_block
#print axioms lift_from_layer

end SeparatingHiddenTriggers
