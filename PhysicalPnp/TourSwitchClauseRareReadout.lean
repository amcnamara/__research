import PhysicalPnp.TourSwitchClauseRareSector

/-! Uniform control averaging hides the single exceptional sector from
every bounded score invariant under site relabeling. As a concrete case,
all normalized power traces of these opposite-verdict raw files stay
within 2⁻ᵐ, at arbitrary observation times. -/
namespace PhysicalPnp.TourSwitchClauseRouter.RareSector

open Std.Sat Equiv Equiv.Perm

noncomputable def meanResponse (n : ℕ) (sign : Bool) (score : Perm (labels n)→ℝ) :=
  (∑a,score (action n sign a))/(2:ℝ)^(n+1)

theorem mean_difference (n : ℕ) (score : Perm (labels n)→ℝ)
    (invariant : ∀ (e p : Perm (labels n)),score (e.permCongr p)=score p) :
    meanResponse n true score-meanResponse n false score =
      (score (action n true (target n))-score (action n false (target n)))/(2:ℝ)^(n+1) := by
  rw [meanResponse,meanResponse,←sub_div,←Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_eq_single (target n)
  · intro a _ apart
    obtain ⟨e,eq⟩:=other_sectors n a apart
    rw [←eq,invariant,sub_self]
  · simp

theorem bounded_response (n : ℕ) (score : Perm (labels n)→ℝ)
    (invariant : ∀ (e p : Perm (labels n)),score (e.permCongr p)=score p)
    (bounded : ∀p,0≤score p ∧ score p≤1) :
    |meanResponse n true score-meanResponse n false score|≤1/(2:ℝ)^(n+1) := by
  rw [mean_difference n _ invariant,abs_div,abs_of_pos (by positivity : 0<(2:ℝ)^(n+1))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  obtain ⟨lo,hi⟩:=bounded (action n true (target n))
  obtain ⟨lo',hi'⟩:=bounded (action n false (target n))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem return_count_congr (e p : Perm V) [Fintype V] [DecidableEq V] (t : ℕ) :
    (returnSites (e.permCongr p) t).card=(returnSites p t).card := by
  have step (i : ℕ) (x : V) : ((e.permCongr p)^i) (e x)=e ((p^i) x) := by
    induction i with
    | zero=>simp
    | succ i ih=> rw [pow_succ',mul_apply,ih,pow_succ' p,mul_apply]; simp
  simp only [returnSites,Finset.card_filter]
  rw [←Equiv.sum_comp e (fun y=>if ((e.permCongr p)^t) y=y then (1:ℕ) else 0)]
  simp only [step,EmbeddingLike.apply_eq_iff_eq]

noncomputable def returnFraction (n t : ℕ) (p : Perm (labels n)) :=
  ((returnSites p t).card:ℝ)/Fintype.card (labels n)

private theorem full (n : ℕ) (sign : Bool) : ClauseOccurrenceQuotient.Full (formula n sign) := by
  intro i
  exact ⟨[(i,true)],List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i,rfl⟩),by simp⟩

theorem file_trace (n t : ℕ) (sign : Bool) : rawPowerTrace (file n sign) t=powerTrace (formula n sign) t :=
  spelled_trace _ _ (full n sign) Fin.valEmbedding (HistoryCNF.parse_serialize _) t

theorem fraction_on_file (n t : ℕ) (sign : Bool) :
    meanResponse n sign (returnFraction n t) =
      (rawPowerTrace (file n sign) t).re/((2:ℝ)^(n+1)*Fintype.card (labels n)) := by
  rw [file_trace,powerTrace,matrix_trace_returns,device,controlled_returns]
  have rearranged (a : Control n) : (returnSites (program (slots (formula n sign)) (formula n sign) a) t).card=
      (returnSites (action n sign a) t).card := by rw [same_slots n sign]; rfl
  simp_rw [rearranged]
  simp only [meanResponse,returnFraction,←Finset.sum_div,Nat.cast_sum,Complex.re_sum,Complex.natCast_re]
  ring

/-- Every integer time is allowed on exactly the same pair of files. -/
theorem all_raw_times (n t : ℕ) :
    |(rawPowerTrace (file n true) t).re-(rawPowerTrace (file n false) t).re|/
      ((2:ℝ)^(n+1)*Fintype.card (labels n))≤1/(2:ℝ)^(n+1) := by
  have nonempty : 0<(Fintype.card (labels n):ℝ) := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card (labels n))
  have bound (p : Perm (labels n)) : 0≤returnFraction n t p ∧ returnFraction n t p≤1 := by
    unfold returnFraction
    exact ⟨by positivity,(div_le_one nonempty).2 (by exact_mod_cast Finset.card_le_univ (returnSites p t))⟩
  have small:=bounded_response n (returnFraction n t)
    (fun e p=>by unfold returnFraction; rw [return_count_congr]) bound
  simpa only [fraction_on_file,←sub_div,abs_div,abs_of_pos (by positivity : 0<(2:ℝ)^(n+1)*Fintype.card (labels n))] using small

end PhysicalPnp.TourSwitchClauseRouter.RareSector
