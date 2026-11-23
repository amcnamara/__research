import PhysicalPnp.GibbsSingleSpin
import PhysicalPnp.VerifierActivationBarrier

/-! A finite-time preparation bound on the actual padded two-track verifier,
including an explicit heat-bath control for a one-transition input language. -/

namespace PhysicalPnp.VerifierGibbsBarrier

open VerifierCliquePadding (State energy start)
open LocalReferenceSpin (Formula)
open GibbsBarrier (Kernel Subinvariant hit)

noncomputable section

abbrev PhysicalSpin (F : Formula d) (k : ℕ) :=
  IsingPatchLayout.Spin (IsingListPatch.order (VerifierCliquePadding.nv F k) (VerifierCliquePadding.ne F k))

abbrev Better (F : Formula d) (k : ℕ) (s : State F k) := energy F k s < energy F k (start F k)
def height (k : ℕ) := 4*k*(k+1)-2

theorem wall (F : Formula d) (k : ℕ) :
    GibbsBarrier.Barrier (fun x y => hammingDist x y ≤ 1) (start F k) (Better F k)
      (fun x => energy F k (start F k) + height k ≤ energy F k x) := by
  intro t q origin steps improves
  exact VerifierActivationBarrier.above_start F k q origin (fun i => by simpa only [hammingDist_comm (q i.succ)] using steps i) improves

theorem finite_time (F : Formula d) (k t : ℕ) (K : Kernel (State F k))
    (localMove : ∀ x y, 0<K.prob x y → hammingDist x y ≤ 1) {z : ℝ}
    (positive : 0<z) (cold : z≤1) (inv : Subinvariant K (fun x => z^(energy F k x))) :
    hit K (Better F k) t (start F k) ≤ (t+1:ℝ)*Fintype.card (State F k)*z^(height k) :=
  GibbsBarrier.hit_bound K _ _ _ _ localMove positive cold inv _ t (wall F k)

theorem raw_verifier (V : Machine) (x : Word) (w clock k t : ℕ) (total : Thermal.TotalAt V x w clock)
    (K : Kernel (State (ParsimoniousCNF.verifierCNF V x w clock) k))
    (localMove : ∀ a b, 0<K.prob a b → hammingDist a b ≤ 1) {z : ℝ} (positive : 0<z) (cold : z≤1)
    (inv : Subinvariant K (fun a => z^(energy (ParsimoniousCNF.verifierCNF V x w clock) k a))) :
    let F := ParsimoniousCNF.verifierCNF V x w clock
    ((∃ a, Better F k a) ↔ Thermal.Accepts V x w clock) ∧
      hit K (Better F k) t (start F k) ≤ (t+1:ℝ)*Fintype.card (State F k)*z^(height k) :=
  ⟨VerifierCliquePadding.verifier_iff V x w clock k total,finite_time _ k t K localMove positive cold inv⟩

theorem scan (F : Formula d) (k t : ℕ) {z : ℝ} (positive : 0<z) (cold : z≤1)
    (law : GibbsSingleSpin.Law (PhysicalSpin F k)) :
    hit (GibbsSingleSpin.randomScan (energy F k) positive law) (Better F k) t (start F k) ≤
      (t+1:ℝ)*Fintype.card (State F k)*z^(height k) :=
  finite_time F k t _ (GibbsSingleSpin.randomScan_support _ positive law) positive cold
    (fun y => (GibbsSingleSpin.randomScan_preserves _ positive law y).le)

theorem state_count (F : Formula d) (k : ℕ) :
    Fintype.card (State F k) = 2^Fintype.card (PhysicalSpin F k) := by
  change Fintype.card (PhysicalSpin F k → Bool) = _
  simp

/-- This very cold scale pays for the whole spin entropy in the conservative bound. -/
def fugacity (F : Formula d) (k : ℕ) : ℝ := 1 / (2*(Fintype.card (State F k):ℝ))

theorem fugacity_spec (F : Formula d) (k : ℕ) :
    0<fugacity F k ∧ fugacity F k≤1/2 ∧ Fintype.card (State F k)*fugacity F k=1/2 := by
  have nonempty : 0<Fintype.card (State F k) := Fintype.card_pos_iff.mpr ⟨start F k⟩
  have one : (1:ℝ) ≤ Fintype.card (State F k) := by exact_mod_cast nonempty
  unfold fugacity
  refine ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by linarith),?_⟩
  field_simp
  rw [mul_comm]

def uniform (F : Formula d) (k : ℕ) : GibbsSingleSpin.Law (PhysicalSpin F k) where
  p _ := 1/(Fintype.card (PhysicalSpin F k):ℝ)
  nonneg _ := by positivity
  total := by
    let i := VerifierCliquePadding.labels F k (.inl (IsingImprovementRadius.selectorVertex F false))
    let v : PhysicalSpin F k := .inl (IsingListPatch.original _ i,0,0)
    have positive : 0<Fintype.card (PhysicalSpin F k) := Fintype.card_pos_iff.mpr ⟨v⟩
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,one_div]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr positive.ne')

def coldScan (F : Formula d) (k : ℕ) := GibbsSingleSpin.randomScan (energy F k) (fugacity_spec F k).1 (uniform F k)

theorem cold_scan (F : Formula d) (k t : ℕ) (nonzero : 0<height k) :
    hit (coldScan F k) (Better F k) t (start F k) ≤ (t+1:ℝ)/(2:ℝ)^(height k) := by
  obtain ⟨pos,half,cancel⟩ := fugacity_spec F k
  have total := scan F k t pos (half.trans (by norm_num)) (uniform F k)
  have product_le : (Fintype.card (State F k):ℝ)*(fugacity F k)^(height k) ≤ (1/2:ℝ)^(height k) := by
    obtain ⟨h,hh⟩ := Nat.exists_eq_succ_of_ne_zero nonzero.ne'
    rw [hh,pow_succ,pow_succ,mul_comm ((fugacity F k)^h) (fugacity F k),← mul_assoc,cancel,mul_comm (1/2:ℝ)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos.le half h) (by norm_num)
  apply total.trans
  rw [mul_assoc,div_eq_mul_inv,← inv_pow]
  exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using product_le) (by positivity)

/-- The first symbol is accepted in one machine step. Its physical target
exists, yet this stated cold heat bath reaches it by step 1023 with probability at most 1/4096. -/
theorem one_step_control (n : ℕ) :
    let F := FirstSymbolControl.formula true n
    (∃ a, Better F 2 a) ∧ hit (coldScan F 2) (Better F 2) 1023 (start F 2) ≤ 1/4096 := by
  dsimp only
  refine ⟨(VerifierActivationBarrier.one_step_control n 2).1,?_⟩
  exact (cold_scan _ 2 1023 (by decide)).trans (by norm_num [height])

def incident (i : IsingPatchLayout.Spin N) : Finset (IsingPatchLayout.Bond N) := by
  classical
  exact Finset.univ.filter (fun b : IsingPatchLayout.Bond N => (IsingPatchLayout.ends b).1=i ∨ (IsingPatchLayout.ends b).2=i)

private theorem mem_incident (i : IsingPatchLayout.Spin N) (b : IsingPatchLayout.Bond N) :
    b∈incident i ↔ (IsingPatchLayout.ends b).1=i ∨ (IsingPatchLayout.ends b).2=i := by
  classical
  simp [incident]

private theorem incident_degree (i : IsingPatchLayout.Spin N) : (incident i).card≤4 := by
  classical
  convert IsingPatchLayout.degree i using 2
  ext b
  simp [incident]

def nearby (neg : IsingPatchNetwork.Cable N → Bool) (i : IsingPatchLayout.Spin N) (x : IsingPatchLayout.State N) :=
  ∑ b ∈ incident i, IsingSignedPatch.bondCost neg x b

private def outside (neg : IsingPatchNetwork.Cable N → Bool) (i : IsingPatchLayout.Spin N) (x : IsingPatchLayout.State N) :=
  ∑ b ∈ (incident i)ᶜ, IsingSignedPatch.bondCost neg x b

private theorem split_energy (neg : IsingPatchNetwork.Cable N → Bool) (i : IsingPatchLayout.Spin N) (x : IsingPatchLayout.State N) :
    IsingSignedPatch.physicalEnergy neg x = nearby neg i x + outside neg i x :=
  (Finset.sum_add_sum_compl (incident i) (IsingSignedPatch.bondCost neg x)).symm

private theorem outside_flip (neg : IsingPatchNetwork.Cable N → Bool) (i : IsingPatchLayout.Spin N) (x : IsingPatchLayout.State N) :
    outside neg i (GibbsSingleSpin.flip i x) = outside neg i x := by
  apply Finset.sum_congr rfl
  intro b hb
  have absent : ¬((IsingPatchLayout.ends b).1=i ∨ (IsingPatchLayout.ends b).2=i) :=
    fun e => Finset.mem_compl.mp hb ((mem_incident i b).mpr e)
  have hl : (IsingPatchLayout.ends b).1 ≠ i := fun h => absent (.inl h)
  have hr : (IsingPatchLayout.ends b).2 ≠ i := fun h => absent (.inr h)
  simp only [IsingSignedPatch.bondCost,GibbsSingleSpin.flip,if_neg hl,if_neg hr]

/-- After choosing a physical site, the heat-bath coin depends only on the
incident unit bonds. Every nonincident term cancels from the conditional law. -/
theorem four_bond_update (F : Formula d) (k : ℕ) {z : ℝ} (positive : 0<z)
    (i : PhysicalSpin F k) (x : State F k) :
    let neg := IsingListPatch.cableSign (VerifierCliquePadding.network F k)
    let y := GibbsSingleSpin.flip i x
    (incident i).card ≤ 4 ∧ (GibbsSingleSpin.site (energy F k) positive i).prob x y =
      z^(nearby neg i y) / (z^(nearby neg i x)+z^(nearby neg i y)) := by
  dsimp only
  refine ⟨incident_degree i,?_⟩
  have different : GibbsSingleSpin.flip i x ≠ x := by
    intro eq
    have h := GibbsSingleSpin.flip_distance i x
    rw [eq,hammingDist_self] at h
    contradiction
  let neg := IsingListPatch.cableSign (VerifierCliquePadding.network F k)
  let y := GibbsSingleSpin.flip i x
  have coin : (GibbsSingleSpin.site (energy F k) positive i).prob x y =
      z^(IsingSignedPatch.physicalEnergy neg y) / (z^(IsingSignedPatch.physicalEnergy neg x)+z^(IsingSignedPatch.physicalEnergy neg y)) := by
    change (if y=x then _ else 0) + (if y=y then _ else 0) = _
    rw [if_neg different,if_pos rfl,zero_add]
    rfl
  rw [coin,split_energy neg i y,split_energy neg i x,outside_flip neg i x]
  simp only [pow_add,← add_mul]
  exact mul_div_mul_right _ _ (pow_pos positive _).ne'

end

end PhysicalPnp.VerifierGibbsBarrier
