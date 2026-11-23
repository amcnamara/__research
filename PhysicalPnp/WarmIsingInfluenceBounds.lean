import PhysicalPnp.WarmIsingInfluenceLocal

/-! Dobrushin influence for arbitrary partial pins on the actual signed two-track lattice. -/

namespace PhysicalPnp.WarmIsingInfluence

variable {V J : Type*} [DecidableEq V] [Fintype J] [DecidableEq J]

def neighborhood (G : SignedCut.Network V J) (i : V) := (GibbsPatterns.neighbors G i).image (other G i)

omit [DecidableEq J] in
private theorem orientation (G : SignedCut.Network V J) (i : V) (e : J) (he : e ∈ GibbsPatterns.neighbors G i) :
    (G.left e = i ∧ G.right e = other G i e) ∨ (G.right e = i ∧ G.left e = other G i e) := by
  have touch : G.left e = i ∨ G.right e = i := (Finset.mem_filter.mp he).2
  by_cases eq : G.left e = i
  · exact .inl ⟨eq,by simp [other,eq]⟩
  · exact .inr ⟨touch.resolve_left eq,by simp [other,eq]⟩

omit [DecidableEq J] in
theorem mem_neighborhood (G : SignedCut.Network V J) (i j : V) : j ∈ neighborhood G i ↔
    ∃ e, G.left e = i ∧ G.right e = j ∨ G.right e = i ∧ G.left e = j := by
  constructor
  · rintro h
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
    exact ⟨e,orientation G i e he⟩
  · rintro ⟨e,⟨hl,hr⟩|⟨hr,hl⟩⟩
    · exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inl hl⟩,by simp [other,hl,hr]⟩
    · refine Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inr hr⟩,?_⟩
      by_cases h : G.left e = i
      · rw [other,if_pos h,hr]
        exact h.symm.trans hl
      · rw [other,if_neg h]
        exact hl

omit [DecidableEq J] in
theorem neighbor_symm (G : SignedCut.Network V J) (i j : V) : j ∈ neighborhood G i ↔ i ∈ neighborhood G j := by
  rw [mem_neighborhood,mem_neighborhood]
  exact exists_congr (fun e => by tauto)

omit [DecidableEq J] in
private theorem other_inj (G : SignedCut.Network V J) (simple : Simple G) (i : V) :
    Set.InjOn (other G i) ↑(GibbsPatterns.neighbors G i) := by
  intro a ha b hb eq
  apply simple.unique_pair
  rcases orientation G i a ha with ⟨al,ar⟩|⟨ar,al⟩ <;> rcases orientation G i b hb with ⟨bl,br⟩|⟨br,bl⟩
  · exact .inl ⟨al.trans bl.symm,ar.trans (eq.trans br.symm)⟩
  · exact .inr ⟨al.trans br.symm,ar.trans (eq.trans bl.symm)⟩
  · exact .inr ⟨al.trans (eq.trans br.symm),ar.trans bl.symm⟩
  · exact .inl ⟨al.trans (eq.trans bl.symm),ar.trans br.symm⟩

/-- All other spins can change, but only disagreements among neighbors contribute. -/
theorem site_bound (G : SignedCut.Network V J) (simple : Simple G) {z : ℝ} (pos : 0 < z) (cold : z ≤ 1)
    (i : V) (x y : V → Bool) :
    |(GibbsHeatCoins.coins (SignedCut.energy G) pos).prob i x true -
     (GibbsHeatCoins.coins (SignedCut.energy G) pos).prob i y true| ≤
    ((neighborhood G i).filter (fun j => x j ≠ y j)).card * influence z := by
  rw [coin_local G simple.loopless,coin_local G simple.loopless]
  have h := local_hamming pos cold (GibbsPatterns.neighbors G i) (vote G i x) (vote G i y)
  have eq : ((GibbsPatterns.neighbors G i).filter (fun e => vote G i x e ≠ vote G i y e)) =
      (GibbsPatterns.neighbors G i).filter (fun e => x (other G i e) ≠ y (other G i e)) := by
    ext e
    cases s : G.negative e <;> simp [vote,s]
  rw [eq] at h
  unfold neighborhood
  rw [Finset.filter_image,Finset.card_image_of_injOn ((other_inj G simple i).mono (Finset.filter_subset _ _))]
  exact h

theorem one_neighbor (G : SignedCut.Network V J) (simple : Simple G) {z : ℝ} (pos : 0 < z) (cold : z ≤ 1)
    (i j : V) (x y : V → Bool) (otherSame : ∀ k, k ≠ j → x k = y k) :
    |(GibbsHeatCoins.coins (SignedCut.energy G) pos).prob i x true -
     (GibbsHeatCoins.coins (SignedCut.energy G) pos).prob i y true| ≤
      if j ∈ neighborhood G i then influence z else 0 := by
  have h := site_bound G simple pos cold i x y
  let changed := (neighborhood G i).filter (fun k => x k ≠ y k)
  have sub : changed ⊆ {j} := by
    intro k hk
    apply Finset.mem_singleton.mpr
    by_contra diff
    exact (Finset.mem_filter.mp hk).2 (otherSame k diff)
  have coef : 0 ≤ influence z := div_nonneg (sub_nonneg.mpr cold) (by positivity)
  split
  · have card : (changed.card:ℝ) ≤ 1 := by exact_mod_cast (Finset.card_le_card sub).trans_eq (Finset.card_singleton _)
    exact h.trans (mul_le_of_le_one_left coef card)
  · rename_i absent
    have empty : changed = ∅ := Finset.eq_empty_of_forall_not_mem fun k hk =>
      absent ((Finset.mem_singleton.mp (sub hk)) ▸ (Finset.mem_filter.mp hk).1)
    change _ ≤ changed.card * influence z at h
    simpa [empty] using h

omit [DecidableEq V] in
/-- Total variation between the two binary output laws is precisely their
difference on the outcome `true`. -/
theorem binary_tv (coin : GibbsLastUpdate.Coins V) (i : V) (x y : V → Bool) :
    (∑ b, |coin.prob i x b - coin.prob i y b|)/2 = |coin.prob i x true - coin.prob i y true| := by
  have hx := coin.normalized i x
  have hy := coin.normalized i y
  rw [Fintype.sum_bool] at hx hy ⊢
  have opposite : coin.prob i x false - coin.prob i y false = -(coin.prob i x true - coin.prob i y true) := by linarith only [hx,hy]
  rw [opposite,abs_neg]
  ring

/-- Changing one free coordinate has zero effect at nonneighbors, and at
most the single-bond influence at a free neighbor, under arbitrary pins. -/
theorem pinned_one_tv (G : SignedCut.Network V J) (simple : Simple G) {z : ℝ} (pos : 0 < z) (cold : z ≤ 1)
    (pins : Finset V) (fixed : V → Bool) (i j : Free pins) (x y : Free pins → Bool)
    (otherSame : ∀ k, k ≠ j → x k = y k) :
    (∑ b, |(GibbsHeatCoins.coins (pinnedEnergy G pins fixed) pos).prob i x b -
      (GibbsHeatCoins.coins (pinnedEnergy G pins fixed) pos).prob i y b|)/2 ≤
      if j.val ∈ neighborhood G i.val then influence z else 0 := by
  rw [binary_tv,pinned_coin,pinned_coin]
  apply one_neighbor G simple pos cold
  intro k diff
  by_cases locked : k ∈ pins
  · simp [extend,locked]
  · simp only [extend,dif_neg locked]
    exact otherSame ⟨k,locked⟩ (fun eq => diff (congrArg Subtype.val eq))

variable [Fintype V]

omit [DecidableEq J] in
private theorem double_count (G : SignedCut.Network V J) (D : ℕ) (degree : ∀ i, (GibbsPatterns.neighbors G i).card ≤ D)
    (x y : V → Bool) :
    ∑ i, ((neighborhood G i).filter (fun j => x j ≠ y j)).card ≤ D * hammingDist x y := by
  let changed := Finset.univ.filter (fun j => x j ≠ y j)
  have eq (i : V) : (neighborhood G i).filter (fun j => x j ≠ y j) = changed.filter (fun j => i ∈ neighborhood G j) := by
    ext j
    simp [changed,neighbor_symm G i j,and_comm]
  calc
    _ = ∑ i : V, ∑ j ∈ changed, if i ∈ neighborhood G j then 1 else 0 := by simp only [eq,Finset.card_filter]
    _ = ∑ j ∈ changed, (neighborhood G j).card := by rw [Finset.sum_comm]; simp
    _ ≤ ∑ _j ∈ changed, D := Finset.sum_le_sum (fun j _ => (Finset.card_image_le).trans (degree j))
    _ = _ := by simp [changed,hammingDist,Nat.mul_comm]

theorem summed_bound (G : SignedCut.Network V J) (simple : Simple G) (degree : ∀ i, (GibbsPatterns.neighbors G i).card ≤ 4)
    (x y : V → Bool) :
    (∑ i, |(GibbsHeatCoins.coins (SignedCut.energy G) (z:=3/4) (by norm_num)).prob i x true -
      (GibbsHeatCoins.coins (SignedCut.energy G) (z:=3/4) (by norm_num)).prob i y true|) ≤ (4/7:ℝ)*hammingDist x y := by
  let count (i : V) := ((neighborhood G i).filter (fun j => x j ≠ y j)).card
  have h : (∑ i, count i : ℕ) ≤ 4 * hammingDist x y := double_count G 4 degree x y
  have cast : ((∑ i, count i : ℕ):ℝ) ≤ 4*(hammingDist x y:ℝ) := by exact_mod_cast h
  calc
    _ ≤ ∑ i, (count i:ℝ)*influence (3/4) := Finset.sum_le_sum (fun i _ => site_bound G simple (by norm_num) (by norm_num) i x y)
    _ = ((∑ i, count i : ℕ):ℝ) * (1/7:ℝ) := by rw [Nat.cast_sum,Finset.sum_mul,three_quarters]
    _ ≤ _ := by linarith only [cast]

theorem hamming_extend (pins : Finset V) (fixed : V → Bool) (x y : Free pins → Bool) :
    hammingDist (extend pins fixed x) (extend pins fixed y) = hammingDist x y := by
  let d := Finset.univ.filter (fun i : Free pins => x i ≠ y i)
  have eq : Finset.univ.filter (fun i => extend pins fixed x i ≠ extend pins fixed y i) = d.image Subtype.val := by
    ext i
    constructor
    · intro h
      have diff := (Finset.mem_filter.mp h).2
      by_cases hi : i ∈ pins
      · simp [extend,hi] at diff
      · exact Finset.mem_image.mpr ⟨⟨i,hi⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [extend,hi] using diff⟩,rfl⟩
    · intro h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [extend_free] using (Finset.mem_filter.mp hj).2⟩
  change (Finset.univ.filter _).card = d.card
  rw [eq,Finset.card_image_of_injective _ Subtype.val_injective]

theorem pinned_sum (G : SignedCut.Network V J) (simple : Simple G) (degree : ∀ i, (GibbsPatterns.neighbors G i).card ≤ 4)
    (pins : Finset V) (fixed : V → Bool) (x y : Free pins → Bool) :
    (∑ i, |(GibbsHeatCoins.coins (pinnedEnergy G pins fixed) (z:=3/4) (by norm_num)).prob i x true -
      (GibbsHeatCoins.coins (pinnedEnergy G pins fixed) (z:=3/4) (by norm_num)).prob i y true|) ≤ (4/7:ℝ)*hammingDist x y := by
  let coin := GibbsHeatCoins.coins (SignedCut.energy G) (z:=3/4) (by norm_num)
  let f (i : V) := |coin.prob i (extend pins fixed x) true - coin.prob i (extend pins fixed y) true|
  simp only [pinned_coin]
  change (∑ i : Free pins, f i.val) ≤ _
  have eq : (∑ i : Free pins, f i.val) = ∑ j ∈ pinsᶜ, f j := (Finset.sum_subtype pinsᶜ (fun _ => Finset.mem_compl) f).symm
  rw [eq]
  calc
    _ ≤ ∑ j, f j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => abs_nonneg _)
    _ ≤ _ := by simpa only [hamming_extend] using summed_bound G simple degree (extend pins fixed x) (extend pins fixed y)

theorem patch_simple (neg : IsingPatchNetwork.Cable N → Bool) : Simple (SignedCut.ofPatch neg) where
  loopless e eq := by
    change (IsingPatchLayout.ends e).1 = (IsingPatchLayout.ends e).2 at eq
    have dist := IsingPatchLayout.unit_distance e
    simp [eq] at dist
  unique_pair a b both := IsingPatchLayout.no_parallel (both.imp (fun h => Prod.ext h.1 h.2) (fun h => Prod.ext h.1 h.2))

set_option synthInstance.maxSize 1024 in
theorem patch_pinned_sum (neg : IsingPatchNetwork.Cable N → Bool) (pins : Finset (IsingPatchLayout.Spin N))
    (fixed : IsingPatchLayout.State N) (x y : Free pins → Bool) :
    (∑ i, |(GibbsHeatCoins.coins (pinnedEnergy (SignedCut.ofPatch neg) pins fixed) (z:=3/4) (by norm_num)).prob i x true -
      (GibbsHeatCoins.coins (pinnedEnergy (SignedCut.ofPatch neg) pins fixed) (z:=3/4) (by norm_num)).prob i y true|) ≤
      (4/7:ℝ)*hammingDist x y :=
  pinned_sum _ (patch_simple neg) IsingPatchLayout.degree pins fixed x y

end PhysicalPnp.WarmIsingInfluence
