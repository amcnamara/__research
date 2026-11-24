import PhysicalPnp.TourSwitchClauseRaw
import PhysicalPnp.PermutationCycleGapReadout

/-! Optimize the variational cycle gap over the public bank's shared settings.
For a binary SAT file of length L the yes/no threshold has a uniform error
margin of order (L+1)⁻⁴. Finding that optimized value is part of the task. -/
namespace PhysicalPnp.TourSwitchClauseRouter

open Std.Sat PermutationCycleGap

noncomputable def settingGap (F : CNF (Fin n)) (a : Fin n→Bool) : ℝ := gap (program (slots F) F a)
noncomputable def peak (F : CNF (Fin n)) : ℝ := Finset.univ.sup' Finset.univ_nonempty (settingGap F)

theorem site_card (s b : ℕ) : Fintype.card (Site s b)=states s b := by simp [Site,Phase,Block,states]
theorem site_count_two (F : CNF (Fin n)) : 2≤states (slots F) F.length := by
  have low : 2≤slots F+1 := by rw [slot_count]; exact (modulus_spec _).1.two_le
  exact low.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem gap_off (F : CNF (Fin n)) (a : Fin n→Bool) (off : F.eval a=false) : settingGap F a=0 :=
  disconnected_gap _ (fun h=>by rw [(full_cycle_iff F a).1 h] at off; contradiction)

theorem gap_on (F : CNF (Fin n)) (a : Fin n→Bool) (on : F.eval a=true) :
    1/(states (slots F) F.length : ℝ)^2≤settingGap F a := by
  simpa only [site_card] using connected_gap _ ((full_cycle_iff F a).2 on)
    (show 2≤Fintype.card (Site (slots F) F.length) by rw [site_card]; exact site_count_two F)

theorem peak_off (F : CNF (Fin n)) (off : ¬∃a,F.eval a=true) : peak F=0 := by
  apply Finset.sup'_eq_of_forall
  intro a _
  exact gap_off F a (Bool.eq_false_iff.mpr (fun ok=>off ⟨a,ok⟩))

theorem peak_on (F : CNF (Fin n)) (on : ∃a,F.eval a=true) : 1/(states (slots F) F.length : ℝ)^2≤peak F := by
  obtain ⟨a,ok⟩:=on
  exact (gap_on F a ok).trans (Finset.le_sup' (settingGap F) (Finset.mem_univ a))

noncomputable def rawPeak (w : Word) : ℝ :=
  match SpectralRawFormula.parse w with
  | none => 0
  | some p => peak p.formula

noncomputable def margin (L : ℕ) : ℝ := 1/(4*((L:ℝ)+1)^4)

theorem margin_pos (L : ℕ) : 0<margin L := by unfold margin; positivity

theorem raw_peak_off (w : Word) (off : HistoryCNF.binarySATLanguage w=false) : rawPeak w=0 := by
  cases h : SpectralRawFormula.parse w with
  | none => simp [rawPeak,h]
  | some p =>
    rw [rawPeak,h]
    apply peak_off
    intro ok
    have yes := (HistoryCNF.binarySATLanguage_correct w).2 ((SpectralRawFormula.parse_sat w).2 ⟨p,h,ok⟩)
    simp [off] at yes

theorem raw_peak_on (w : Word) (on : HistoryCNF.binarySATLanguage w=true) : margin w.length≤rawPeak w := by
  obtain ⟨p,found,ok⟩:=(SpectralRawFormula.parse_sat w).1 ((HistoryCNF.binarySATLanguage_correct w).1 on)
  rw [rawPeak,found]
  apply le_trans _ (peak_on p.formula ok)
  have size:= (raw_sizes w p found).2.1
  let d:=states (slots p.formula) p.formula.length
  have lo : 0<(d:ℝ) := by exact_mod_cast (show 0<d from lt_of_lt_of_le (by decide : 0<2) (site_count_two _))
  have hi : (d:ℝ)≤2*((w.length:ℝ)+1)^2 := by exact_mod_cast size
  unfold margin
  apply one_div_le_one_div_of_le (sq_pos_of_pos lo)
  calc (d:ℝ)^2 ≤ (2*((w.length:ℝ)+1)^2)^2 := by gcongr
       _ = _ := by ring

theorem raw_readout (w : Word) (y : ℝ) (error : |y-rawPeak w|≤margin w.length/4) :
    margin w.length/2<y ↔ HistoryCNF.binarySATLanguage w=true := by
  have pos:=margin_pos w.length
  obtain ⟨lo,hi⟩:=abs_le.mp error
  cases ok : HistoryCNF.binarySATLanguage w
  · rw [raw_peak_off w ok] at hi
    simp only [Bool.false_eq_true,iff_false]
    linarith
  · have bound:=raw_peak_on w ok
    simp only [iff_true]
    linarith

/-- A calibrated observation on every raw file yields a decision language
whose uniform deterministic polynomial-time status is exactly P = NP. -/
noncomputable def observed (meter : Word→ℝ) (w : Word) : Bool :=
  decide (margin w.length/2<meter w)

theorem observation_inP_iff (meter : Word→ℝ) (error : ∀w,|meter w-rawPeak w|≤margin w.length/4) :
    InP (observed meter) ↔ PEqualsNP := by
  have same : observed meter=HistoryCNF.binarySATLanguage := by
    funext w
    exact Bool.eq_iff_iff.mpr ((decide_eq_true_iff).trans (raw_readout w _ (error w)))
  rw [same]
  exact HistoryWriter.Reduction.raw_sat_iff

end PhysicalPnp.TourSwitchClauseRouter
