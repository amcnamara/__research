import PhysicalPnp.WarmBoundaryTransmissionCoupling

/-! At fixed fugacity 3/4, a remote pin influences a single-spin
occupation by at most (4/7)^L across L graph bonds. The surrounding signed
interactions and the values of all additional public pins are arbitrary. -/
namespace PhysicalPnp.WarmBoundaryTransmission

open WarmIsingInfluence (Free Simple extend pinnedEnergy neighborhood)
open GibbsBarrier (mass)
open WarmScanCoupling (Pair diff)
noncomputable section
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

private def extended (pins : Finset V) (a b : V→Bool) (c : Pair (Free pins)→ℝ) (j : V) :=
  mass c (fun p=>diff (extend pins a p.1 j) (extend pins b p.2 j))

private theorem free_delta (pins : Finset V) (a b : V→Bool) (c : Pair (Free pins)→ℝ) (j : Free pins) :
    extended pins a b c j.val=delta c j := by simp only [extended,WarmIsingInfluence.extend_free,delta]

private theorem compare_site (G : SignedCut.Network V J) (simple : Simple G) (pins : Finset V) (a b : V→Bool)
    (c : Pair (Free pins)→ℝ) (nonneg : ∀p,0≤c p) (i : Free pins) :
    mass c (fun p=>|(GibbsHeatCoins.coins (pinnedEnergy G pins a) (z:=3/4) (by norm_num)).prob i p.1 true-
      (GibbsHeatCoins.coins (pinnedEnergy G pins b) (z:=3/4) (by norm_num)).prob i p.2 true|) ≤
      (∑j∈neighborhood G i.val,extended pins a b c j)*(1/7:ℝ) := by
  let f (p : Pair (Free pins)) (j : V) := diff (extend pins a p.1 j) (extend pins b p.2 j)
  let S := neighborhood G i.val
  have score (p : Pair (Free pins)) : ((S.filter (fun j=>extend pins a p.1 j≠extend pins b p.2 j)).card:ℝ)=∑j∈S,f p j := by
    rw [Finset.card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases same : extend pins a p.1 j=extend pins b p.2 j <;> simp [f,diff,same]
  have point (p : Pair (Free pins)) := WarmIsingInfluence.site_bound G simple (z:=3/4) (by norm_num) (by norm_num)
    i.val (extend pins a p.1) (extend pins b p.2)
  have coeff : WarmIsingInfluence.influence (3/4)=1/7 := by norm_num [WarmIsingInfluence.influence]
  simp only [WarmIsingInfluence.pinned_coin]
  apply (mass_mono nonneg (fun p=> (point p).trans_eq (congrArg₂ (·*·) (score p) coeff))).trans_eq
  change (∑p,c p*((∑j∈S,f p j)*(1/7:ℝ)))=(∑j∈S,∑p,c p*f p j)*(1/7:ℝ)
  simp only [←mul_assoc,←Finset.sum_mul,Finset.mul_sum]
  congr 1
  exact Finset.sum_comm

/-- Any number of other coordinates may already be pinned, with arbitrary
common values. Only one boundary coordinate may differ between the two laws. -/
theorem remote_pinned (G : SignedCut.Network V J) (simple : Simple G) (degree : ∀i,(GibbsPatterns.neighbors G i).card≤4)
    (pins : Finset V) (a b : V→Bool) (s : V) (agree : ∀i∈pins,i≠s→a i=b i)
    (t : Free pins) (L : ℕ) (far : separated G s L t.val) :
    |GibbsPatterns.probability (pinnedEnergy G pins a) (3/4:ℝ) (fun x=>x t=true)-
      GibbsPatterns.probability (pinnedEnergy G pins b) (3/4:ℝ) (fun x=>x t=true)|≤(4/7:ℝ)^L := by
  let E := pinnedEnergy G pins a
  let F := pinnedEnergy G pins b
  obtain ⟨c,ok,updates⟩ := local_comparison E F (z:=3/4) (by norm_num)
  let D := extended pins a b c
  have base (j : V) : D j≤1 := by
    have point (p : Pair (Free pins)) : diff (extend pins a p.1 j) (extend pins b p.2 j)≤1 := by unfold diff; split <;> norm_num
    simpa only [D,extended,mass,mul_one,legal_total _ _ ok.2] using mass_mono ok.1.1 point
  have localStep (j : Free pins) : D j.val≤(∑v∈neighborhood G j.val,D v)*(1/7:ℝ) :=
    (free_delta pins a b c j).le.trans ((updates j).trans (compare_site G simple pins a b c ok.1.1 j))
  have decay (l : ℕ) (j : V) (dist : separated G s l j) : D j≤(4/7:ℝ)^l := by
    induction l generalizing j with
    | zero => simpa using base j
    | succ l ih =>
      obtain ⟨distinct,further⟩ := (separated_succ G s j l).mp dist
      by_cases pinned : j∈pins
      · have zero : D j=0 := by simp [D,extended,WarmIsingInfluence.extend_pinned _ _ _ pinned,agree j pinned distinct,diff,mass]
        rw [zero]; positivity
      · have size : (neighborhood G j).card≤4 := (Finset.card_image_le).trans (degree j)
        have sr : ((neighborhood G j).card:ℝ)≤4 := by exact_mod_cast size
        have pnon : 0≤(4/7:ℝ)^l := by positivity
        calc
          D j ≤ (∑v∈neighborhood G j,D v)*(1/7:ℝ) := localStep ⟨j,pinned⟩
          _ ≤ (∑_v∈neighborhood G j,(4/7:ℝ)^l)*(1/7:ℝ) := by
            exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum (fun v hv=>ih v (further v hv))) (by norm_num)
          _ ≤ _ := by
            rw [Finset.sum_const,nsmul_eq_mul,pow_succ]
            nlinarith only [mul_le_mul_of_nonneg_right sr pnon]
  exact (probability_difference E F (by norm_num : (0:ℝ)<3/4) c ok t).trans
    ((free_delta pins a b c t).symm.le.trans (decay L t.val far))

theorem remote (G : SignedCut.Network V J) (simple : Simple G) (degree : ∀i,(GibbsPatterns.neighbors G i).card≤4)
    (s t : V) (distinct : s≠t) (L : ℕ) (far : separated G s L t) :
    |occ G s t distinct false-occ G s t distinct true|≤(4/7:ℝ)^L := by
  apply remote_pinned G simple degree {s} _ _ s _ (readSite s t distinct) L far
  intro j hj ne
  exact (ne (Finset.mem_singleton.mp hj)).elim

end
end PhysicalPnp.WarmBoundaryTransmission
