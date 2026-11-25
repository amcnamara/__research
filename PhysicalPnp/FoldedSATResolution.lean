import PhysicalPnp.FoldedSAT

/-! Each accepted Boolean chamber survives simultaneous vector perturbations.
Its diameter is exactly 4⁻ⁿ on the physical input axis. The scalar slope on
that chamber is 2·4ⁿ. -/

namespace PhysicalPnp.FoldedSAT

open RobustRibbon (Interval mix slab)
open RobustWitness (Formula)
open CubeFaceZero

noncomputable section

private def leftEnd : Interval := ⟨0,by norm_num⟩
private def rightEnd : Interval := ⟨1,by norm_num⟩

private theorem branch_dist (b : Bool) (x y : Interval) :
    |(branch b x).val-(branch b y).val| = |x.val-y.val| / 4 := by
  cases b
  · change |x.val/4-y.val/4|=_
    rw [←sub_div,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
  · change |(1-x.val/4)-(1-y.val/4)|=_
    rw [show (1-x.val/4)-(1-y.val/4) = (y.val-x.val)/4 by ring,abs_div,
      abs_of_nonneg (by norm_num : (0:ℝ)≤4),abs_sub_comm]

theorem spacing (s : Fin n → Bool) (x y : Interval) :
    |(pack n s x).val-(pack n s y).val| = |x.val-y.val| / 4^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,pack,branch_dist,ih,pow_succ,div_div]

private theorem mix_branch (b : Bool) (a c t : Interval) :
    mix (branch b a) (branch b c) t = branch b (mix a c t) := by
  apply Subtype.ext
  cases b <;> simp [mix,branch] <;> ring

theorem affine_chamber (s : Fin n → Bool) (a b t : Interval) :
    mix (pack n s a) (pack n s b) t = pack n s (mix a b t) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack,pack,mix_branch,ih,pack]

theorem separate_root (F : Formula n) (s : Fin n → Bool) (yes : F.eval s = true)
    (g : Cube 3 → Fin 3 → ℝ) (hg : Continuous g) (err : Within 1 g (device F)) :
    ∃ x t, coordinate x 0 = pack n s t ∧ g x = 0 := by
  have lo : signal F (pack n s leftEnd).val ≤ -1 := by rw [live F s yes];norm_num [leftEnd]
  have hi : 1 ≤ signal F (pack n s rightEnd).val := by rw [live F s yes];norm_num [rightEnd]
  obtain ⟨u,zero⟩ := RobustRibbon.root_in_slab (fun x => signal F x.val) le_rfl
    (pack n s leftEnd) (pack n s rightEnd) lo hi g hg err
  refine ⟨slab (pack n s leftEnd) (pack n s rightEnd) u,coordinate u 0,?_,zero⟩
  change mix (pack n s leftEnd) (pack n s rightEnd) (coordinate u 0)=_
  rw [affine_chamber]
  congr 1
  apply Subtype.ext
  simp [mix,leftEnd,rightEnd]

/-- All satisfying assignments still give distinct perturbed equilibria. -/
theorem surviving_injection (F : Formula n) (g : Cube 3 → Fin 3 → ℝ) (hg : Continuous g)
    (err : Within 1 g (device F)) :
    Nonempty ({s : Fin n → Bool // F.eval s = true} ↪ {x : Cube 3 // g x = 0}) := by
  classical
  have roots (s : {s : Fin n → Bool // F.eval s = true}) := separate_root F s.val s.2 g hg err
  choose x t h using roots
  refine ⟨⟨fun s => ⟨x s,(h s).2⟩,?_⟩⟩
  intro a b eq
  have same : x a = x b := congrArg Subtype.val eq
  apply Subtype.ext
  apply disjoint
  exact (h a).1.symm.trans ((congrArg (fun u => coordinate u 0) same).trans (h b).1)

theorem slope_required (F : Formula n) (s : Fin n → Bool) (yes : F.eval s = true) (K : ℝ)
    (hK : ∀ x y : Interval, |signal F x.val-signal F y.val| ≤ K*|x.val-y.val|) :
    2*4^n ≤ K := by
  have h := hK (pack n s rightEnd) (pack n s leftEnd)
  rw [live F s yes,live F s yes,spacing] at h
  norm_num [rightEnd,leftEnd] at h
  have powPos : (0 : ℝ) < 4^n := by positivity
  apply (le_div_iff₀ powPos).mp
  simpa [div_eq_mul_inv] using h

/-- In a three-component ribbon, a shift of its transverse meter destroys
all zeros once the available error exceeds one. -/
theorem sharp (F : Formula n) {α : ℝ} (nonneg : 0 ≤ α) :
    Robust α (device F) ↔ α ≤ 1 ∧ ∃ s, F.eval s = true := by
  by_cases top : α ≤ 1
  · simp [robust_iff F nonneg top,top]
  · simp only [top,false_and,iff_false]
    intro h
    let g (x : Cube 3) (i : Fin 3) := device F x i + if i=1 then α else 0
    obtain ⟨x,zero⟩ := h g (continuous_pi fun i =>
      ((continuous_apply i).comp (continuous_device F)).add continuous_const) (by
        intro x i; by_cases eq : i=1 <;> simp [g,eq,abs_of_nonneg nonneg,nonneg])
    have off : 2*x.val 1-1+α = 0 := by
      simpa [g,device,RobustRibbon.field] using congrFun zero 1
    have lo : 0 ≤ x.val 1 := x.2.1 _
    linarith

end
end PhysicalPnp.FoldedSAT
