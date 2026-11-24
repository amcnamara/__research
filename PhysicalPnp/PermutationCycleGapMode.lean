import PhysicalPnp.PermutationCycleGap

/-! The cycle energy vanishes precisely on amplitudes constant along
permutation arrows. With multiple orbits, a centered indicator of one orbit
provides a normalized zero-energy excitation. -/
namespace PhysicalPnp.PermutationCycleGap

variable {V : Type*} [Fintype V]

theorem energy_zero_iff (p : Equiv.Perm V) (f : V→ℂ) : energy p f=0 ↔ ∀x,f (p x)=f x := by
  rw [energy,Finset.sum_eq_zero_iff_of_nonneg (fun i _=>sq_nonneg ‖f (p i)-f i‖)]
  simp [sub_eq_zero]

theorem normSq_mul (c : ℂ) (f : V→ℂ) : normSq (fun x=>c*f x)=‖c‖^2*normSq f := by
  simp [normSq,norm_mul,mul_pow,Finset.mul_sum]

theorem normSq_pos (f : V→ℂ) (x : V) (h : f x≠0) : 0<normSq f :=
  (sq_pos_of_pos (norm_pos_iff.mpr h)).trans_le (Finset.single_le_sum (fun i _=>sq_nonneg ‖f i‖) (Finset.mem_univ x))

noncomputable def normalize (f : V→ℂ) : V→ℂ := fun x => ((Real.sqrt (normSq f) : ℂ)⁻¹)*f x

theorem normalize_sum (f : V→ℂ) (h : ∑x,f x=0) : ∑x,normalize f x=0 := by
  simp [normalize,←Finset.mul_sum,h]

theorem normalize_norm (f : V→ℂ) (h : 0<normSq f) : normSq (normalize f)=1 := by
  unfold normalize
  rw [normSq_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']

theorem normalize_energy_zero (p : Equiv.Perm V) (f : V→ℂ) (h : energy p f=0) :
    energy p (normalize f)=0 :=
  (energy_zero_iff p _).2 (fun i=>congrArg (_*·) ((energy_zero_iff p f).1 h i))

theorem disconnected_mode (p : Equiv.Perm V) (disconnected : ¬p.IsCycleOn Set.univ) :
    ∃f : V→ℂ, (∑x,f x)=0 ∧ normSq f=1 ∧ energy p f=0 := by
  classical
  have missing : ∃a b, ¬p.SameCycle a b := by
    by_contra! all_
    exact disconnected ⟨p.bijective.bijOn_univ,fun a _ b _=>all_ a b⟩
  obtain ⟨a,b,apart⟩ := missing
  have card : 0<Fintype.card V := Fintype.card_pos_iff.mpr ⟨a⟩
  let g : V→ℂ := fun x=>if p.SameCycle a x then 1 else 0
  let total := ∑x,g x
  let f : V→ℂ := fun x=>(Fintype.card V : ℂ)*g x-total
  have zero : ∑x,f x=0 := by simp [f,total,Finset.sum_sub_distrib,←Finset.mul_sum,nsmul_eq_mul]
  have flat : energy p f=0 := (energy_zero_iff _ _).2 (fun x=>by
    simp only [f,g,Equiv.Perm.sameCycle_apply_right])
  have gap : f a - f b = (Fintype.card V : ℂ) := by
    simp [f,g,Equiv.Perm.SameCycle.rfl,apart]
  have nz : f a≠0 ∨ f b≠0 := by
    by_contra! none
    rw [none.1,none.2,sub_zero] at gap
    exact (Nat.cast_ne_zero.mpr card.ne' : (Fintype.card V : ℂ)≠0) gap.symm
  have pos : 0<normSq f := nz.elim (normSq_pos f a) (normSq_pos f b)
  exact ⟨normalize f,normalize_sum f zero,normalize_norm f pos,normalize_energy_zero p f flat⟩

theorem mean_zero_state (size : 2≤Fintype.card V) :
    ∃f : V→ℂ, (∑x,f x)=0 ∧ normSq f=1 := by
  classical
  obtain ⟨a,b,ab⟩ := Fintype.one_lt_card_iff.mp size
  let f : V→ℂ := fun x=>(if x=a then 1 else 0) - (if x=b then 1 else 0)
  have zero : ∑x,f x=0 := by simp [f,Finset.sum_sub_distrib]
  have pos := normSq_pos f a (by simp [f,ab])
  exact ⟨normalize f,normalize_sum f zero,normalize_norm f pos⟩

end PhysicalPnp.PermutationCycleGap
