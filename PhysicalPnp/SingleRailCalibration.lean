import PhysicalPnp.SingleRailSpinDecision
import PhysicalPnp.WiringSoftGroundMean

/-! Additive errors on individual junction energies before minimization,
and an independent error in reading the resulting total. An unknown
constant offset at each site attains the mean-energy ambiguity boundary. -/
namespace PhysicalPnp.WiringSoftGround.Calibration

open SharingCircle (Order rot)
open Packing (ground)

def term (a b c : Bool) : ℤ :=
  (a.toNat:ℤ)^2 + ((a.toNat:ℤ)+b.toNat+c.toNat-1)^2

theorem term_bounds (a b c : Bool) : 0≤term a b c ∧ term a b c≤5 := by
  revert a b c;decide

theorem terms (e p : Order n) (s : Fin n→Bool) :
    ∑ i,term (s i) (s (e i)) (s (p i))=energy e p (bits s) := by
  simp only [term,energy,WiringIntegerGround.energy,penalty,row,bits,Finset.sum_add_distrib]

theorem width (e p : Order n) (s : Fin n→Bool) (capacity : 5*n<2^b) :
    (energy e p (bits s)).toNat.size≤b := by
  have high := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (term_bounds (s i) (s (e i)) (s (p i))).2)
  rw [terms] at high
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at high
  apply Nat.size_le.mpr
  apply lt_of_le_of_lt _ capacity
  omega

abbrev Instrument (n : ℕ) := Fin n → Bool → Bool → Bool → ℝ

def total (e p : Order n) (h : Instrument n) (s : Fin n→Bool) : ℝ :=
  ∑ i,h i (s i) (s (e i)) (s (p i))

def Calibrated (h : Instrument n) (δ : ℝ) := ∀ i a b c, |h i a b c-(term a b c:ℝ)|≤δ

private theorem real_terms (e p : Order n) (s : Fin n→Bool) :
    ∑ i,(term (s i) (s (e i)) (s (p i)):ℝ)=((energy e p (bits s):ℤ):ℝ) := by
  exact_mod_cast terms e p s

theorem total_error (e p : Order n) {h : Instrument n} (cal : Calibrated h δ) (s : Fin n→Bool) :
    |total e p h s-((energy e p (bits s):ℤ):ℝ)|≤(n:ℝ)*δ := by
  rw [←real_terms,total,←Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (fun i _ =>
    cal i (s i) (s (e i)) (s (p i)))).trans_eq (by simp))

noncomputable def measured (e p : Order n) (h : Instrument n) : ℝ :=
  (Finset.univ : Finset (Fin n→Bool)).inf' Finset.univ_nonempty (total e p h)

private theorem attained (e p : Order n) (h : Instrument n) : ∃ s,total e p h s=measured e p h := by
  obtain ⟨s,_,eq⟩ := Finset.exists_mem_eq_inf' (s:=Finset.univ) Finset.univ_nonempty (total e p h)
  exact ⟨s,eq.symm⟩

private theorem le_total (e p : Order n) (h : Instrument n) (s : Fin n→Bool) :
    measured e p h≤total e p h s := Finset.inf'_le _ (Finset.mem_univ _)

theorem ground_error (e p : Order n) {h : Instrument n} (cal : Calibrated h δ) :
    |measured e p h-(ground e p:ℝ)|≤(n:ℝ)*δ := by
  obtain ⟨a,ha⟩ := attained e p h
  obtain ⟨b,hb⟩ := Packing.ground_attained e p
  have at_a := (abs_le.mp (total_error e p cal a)).1
  have at_b := (abs_le.mp (total_error e p cal b)).2
  have below : (ground e p:ℝ)≤((energy e p (bits a):ℤ):ℝ) := by exact_mod_cast Packing.ground_le e p a
  have above := le_total e p h b
  rw [ha] at at_a
  rw [hb] at at_b
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem readout (w : Word) {h : Instrument (SingleRailSAT.stations w)} (cal : Calibrated h δ)
    (v η : ℝ) (read : |v-measured (rot _) (SingleRailSAT.program w) h|≤η)
    (budget : (SingleRailSAT.stations w:ℝ)*δ+η<1) :
    v<(SingleRailSAT.stations w:ℝ)/3+1 ↔ HistoryCNF.BinarySAT w := by
  apply SingleRailSAT.Spin.readout
  obtain ⟨a,b⟩ := abs_le.mp (ground_error (rot _) (SingleRailSAT.program w) cal)
  obtain ⟨c,d⟩ := abs_le.mp read
  unfold SingleRailSAT.Spin.minimum
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

def shifted (β : ℝ) : Instrument n := fun _ a b c => (term a b c:ℝ)+β

theorem shifted_calibrated (β : ℝ) : Calibrated (shifted (n:=n) β) |β| := by
  intro i a b c
  simp [shifted]

theorem shifted_min (e p : Order n) (β : ℝ) : measured e p (shifted β)=(ground e p:ℝ)+(n:ℝ)*β := by
  have all (s : Fin n→Bool) :
      total e p (shifted β) s=((energy e p (bits s):ℤ):ℝ)+(n:ℝ)*β := by
    simp [total,shifted,Finset.sum_add_distrib,real_terms]
  obtain ⟨a,ha⟩ := attained e p (shifted β)
  obtain ⟨b,hb⟩ := Packing.ground_attained e p
  have leA : (ground e p:ℝ)≤((energy e p (bits a):ℤ):ℝ) := by exact_mod_cast Packing.ground_le e p a
  have leB := le_total e p (shifted β) b
  rw [all,hb] at leB
  exact le_antisymm leB (by rw [←ha,all];linarith)

theorem matched_bias (j : ℕ) :
    measured (rot _) (WiringGroundMean.copy j true) (shifted (1/(WiringGroundMean.stations j:ℝ))) =
    measured (rot _) (WiringGroundMean.copy j false) (shifted (-(1/(WiringGroundMean.stations j:ℝ)))) := by
  rw [shifted_min,shifted_min]
  have yes := WiringSoftGroundMean.minimum_exact j true
  have no := WiringSoftGroundMean.minimum_exact j false
  simp only [WiringSoftGroundMean.minimum,Bool.false_eq_true,ite_false,ite_true] at yes no
  rw [yes,no]
  have pos : (0:ℝ)<WiringGroundMean.stations j := by unfold WiringGroundMean.stations;positivity
  field_simp [pos.ne']
  ring

end PhysicalPnp.WiringSoftGround.Calibration
