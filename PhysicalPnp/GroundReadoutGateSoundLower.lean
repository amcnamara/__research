import PhysicalPnp.GroundReadoutGateSoundLowerCore

/-! A trial first draws one public setting from a finite normalized law, then
tests all exposed gate blocks using that setting's joint relation. A sound
apparatus has worst-case acceptance at most (2/3)^b on valid critical words. -/

namespace PhysicalPnp.GroundReadoutGateSoundLower

noncomputable def acceptance [Fintype I] (mass : I → ℚ) (R : I → Row b → Prop)
    (x : Row b) : ℚ := by
  classical exact ∑ i, if R i x then mass i else 0

/-- Sum over all 3^b critical words. The same setting is used on all blocks. -/
theorem total_acceptance [Fintype I] (mass : I → ℚ) (R : I → Row b → Prop) (sign : Fin b → Bool) :
    ∑ w : Word b, acceptance mass R (criticalWord sign w) =
      ∑ i,mass i*((accepted sign (R i)).card : ℚ) := by
  classical
  unfold acceptance
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter]
  simp [accepted,mul_comm]

theorem worst_word [Fintype I] (mass : I → ℚ) (nonneg : ∀ i,0≤mass i) (unit : ∑ i,mass i=1)
    (R : I → Row b → Prop) (sign : Fin b → Bool) (closed : ∀ i,Closed (R i))
    (sound : ∀ i x,R i x → Valid sign x) :
    ∃ w : Word b, acceptance mass R (criticalWord sign w) ≤ (2/3 : ℚ)^b := by
  classical
  have upper : ∑ w : Word b, acceptance mass R (criticalWord sign w) ≤ (2:ℚ)^b := by
    rw [total_acceptance]
    calc
      _ ≤ ∑ i,mass i*(2:ℚ)^b := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (nonneg i)
        exact_mod_cast count sign (R i) (closed i) (sound i)
      _ = _ := by rw [← Finset.sum_mul,unit,one_mul]
  have total : (∑ _ : Word b,(2/3:ℚ)^b) = (2:ℚ)^b := calc
    _ = (3:ℚ)^b * (2/3:ℚ)^b := by simp [Word]
    _ = _ := by rw [← mul_pow]; norm_num
  by_contra! high
  have strict := Finset.sum_lt_sum_of_nonempty (s:=Finset.univ) Finset.univ_nonempty (fun w _ => high w)
  exact (not_lt_of_ge upper) (total ▸ strict)

theorem single_le_acceptance [Fintype I] (mass : I → ℚ) (nonneg : ∀ i,0≤mass i)
    (R : I → Row b → Prop) (x : Row b) (i : I) (pass : R i x) :
    mass i ≤ acceptance mass R x := by
  classical
  have positive (j : I) (_ : j∈(Finset.univ : Finset I)) : 0 ≤ if R j x then mass j else 0 := by
    split <;> simp [nonneg]
  simpa only [acceptance,if_pos pass] using Finset.single_le_sum positive (Finset.mem_univ i)

/-- Zero false acceptance may be imposed on the mixed observable itself.
Nonnegativity forces every positive-mass setting to be sound; zero-mass
settings may have arbitrary truth tables. -/
theorem worst_word_one_sided [Fintype I] (mass : I → ℚ) (nonneg : ∀ i,0≤mass i)
    (unit : ∑ i,mass i=1) (R : I → Row b → Prop) (sign : Fin b → Bool)
    (closed : ∀ i,Closed (R i)) (noFalse : ∀ x,¬Valid sign x → acceptance mass R x=0) :
    ∃ w : Word b, acceptance mass R (criticalWord sign w) ≤ (2/3 : ℚ)^b := by
  classical
  let active (i : I) (x : Row b) := 0<mass i ∧ R i x
  have keep_closed (i) : Closed (active i) := fun x y z hx hy hz =>
    ⟨hx.1,closed i x y z hx.2 hy.2 hz.2⟩
  have sound (i x) (pass : active i x) : Valid sign x := by
    by_contra bad
    have le := single_le_acceptance mass nonneg R x i pass.2
    rw [noFalse x bad] at le
    exact (not_lt_of_ge le) pass.1
  obtain ⟨w,hw⟩ := worst_word mass nonneg unit active sign keep_closed sound
  refine ⟨w,le_trans ?_ hw⟩
  apply le_of_eq
  unfold acceptance
  apply Finset.sum_congr rfl
  intro i _
  by_cases pos : 0<mass i
  · simp [active,pos]
  · have zero : mass i=0 := le_antisymm (le_of_not_gt pos) (nonneg i)
    simp [zero]

end PhysicalPnp.GroundReadoutGateSoundLower
