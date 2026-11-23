import PhysicalPnp.WarmBoundaryTransmissionBase

/-! On finite spaces there is a coupling minimizing any fixed transport
cost. Both marginals are specified by all of their observable means. -/
namespace PhysicalPnp.WarmBoundaryTransmission

open GibbsSingleSpin (Law)
open GibbsBarrier (mass Kernel average)
noncomputable section
variable {A B X : Type*} [Fintype A] [Fintype B] [Fintype X]

def Marginals (p : Law A) (q : Law B) (c : A×B→ℝ) :=
  (∀f : A→ℝ,mass c (fun x=>f x.1)=mass p.p f) ∧ (∀f : B→ℝ,mass c (fun x=>f x.2)=mass q.p f)

def Legal (p : Law A) (q : Law B) (c : A×B→ℝ) :=
  c∈Set.Icc (fun _=>0) (fun _=>1) ∧ Marginals p q c

theorem legal_total (p : Law A) (q : Law B) {c : A×B→ℝ} (m : Marginals p q c) : ∑x,c x=1 := by
  simpa only [mass,mul_one,p.total] using m.1 (fun _=>1)

theorem legal_of (p : Law A) (q : Law B) (c : A×B→ℝ) (pos : ∀x,0≤c x) (m : Marginals p q c) : Legal p q c :=
  ⟨⟨pos,fun x=>(Finset.single_le_sum (fun y _=>pos y) (Finset.mem_univ x)).trans_eq (legal_total p q m)⟩,m⟩

private theorem independent (p : Law A) (q : Law B) : Legal p q (fun x=>p.p x.1*q.p x.2) := by
  apply legal_of _ _ _ (fun _=>mul_nonneg (p.nonneg _) (q.nonneg _))
  constructor
  · intro f
    simp only [mass,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    simp only [←Finset.sum_mul,←Finset.mul_sum,q.total,mul_one]
  · intro f
    simp only [mass,Fintype.sum_prod_type,mul_assoc,←Finset.mul_sum,←Finset.sum_mul,p.total,one_mul]

private theorem closed_marginals (p : Law A) (q : Law B) : IsClosed {c | Marginals p q c} := by
  change IsClosed ({c | ∀f : A→ℝ,mass c (fun x : A×B=>f x.1)=mass p.p f} ∩
    {c | ∀f : B→ℝ,mass c (fun x : A×B=>f x.2)=mass q.p f})
  simp only [Set.setOf_forall]
  apply IsClosed.inter <;> apply isClosed_iInter <;> intro f <;> apply isClosed_eq _ continuous_const <;> unfold mass <;> fun_prop

/-- The minimum is over all joint laws, before any choice of coordinates
to update. -/
theorem optimal (p : Law A) (q : Law B) (cost : A×B→ℝ) :
    ∃c,Legal p q c ∧ ∀c',Legal p q c' → mass c cost≤mass c' cost := by
  have compact : IsCompact {c | Legal p q c} := isCompact_Icc.inter_right (closed_marginals p q)
  have continuous : Continuous (fun c : A×B→ℝ=>mass c cost) := by unfold mass; fun_prop
  obtain ⟨c,ok,least⟩ := compact.exists_isMinOn ⟨_,independent p q⟩ continuous.continuousOn
  exact ⟨c,ok,fun c' hc=>least hc⟩

def advance (K : Kernel X) (c : X→ℝ) (y : X) := ∑x,c x*K.prob x y

theorem advance_mean (K : Kernel X) (c f : X→ℝ) : mass (advance K c) f=mass c (average K f) := by
  simp only [advance,mass,average,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

theorem advance_nonneg (K : Kernel X) {c : X→ℝ} (pos : ∀x,0≤c x) (y : X) : 0≤advance K c y :=
  Finset.sum_nonneg (fun x _=>mul_nonneg (pos x) (K.nonneg x y))

theorem mass_mono {c f g : X→ℝ} (pos : ∀x,0≤c x) (h : ∀x,f x≤g x) : mass c f≤mass c g :=
  Finset.sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (h x) (pos x))

def law (E : X→ℕ) {z : ℝ} (positive : 0<z) [Nonempty X] : Law X where
  p x := z^(E x)/(∑y,z^(E y))
  nonneg _ := by positivity
  total := by
    rw [←Finset.sum_div]
    exact div_self (Finset.sum_pos (fun _ _=>pow_pos positive _) Finset.univ_nonempty).ne'

theorem law_event [Nonempty X] (E : X→ℕ) {z : ℝ} (pos : 0<z)
    (event : X→Prop) [DecidablePred event] :
    mass (law E pos).p (GibbsBarrier.mark event) =
      (∑x,if event x then z^(E x) else 0)/(∑x,z^(E x)) := by
  simp only [mass,law,GibbsBarrier.mark,mul_ite,mul_one,mul_zero,←Finset.sum_div]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  split <;> simp

end
end PhysicalPnp.WarmBoundaryTransmission
