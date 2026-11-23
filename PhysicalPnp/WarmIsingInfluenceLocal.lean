import PhysicalPnp.WarmIsingInfluence

/-! Exact cancellation of the exterior energy and a Hamming bound on arbitrary lists of incident signed votes. -/

namespace PhysicalPnp.WarmIsingInfluence

variable {V J : Type*}

def localCost (s : Finset J) (v : J → Bool) (b : Bool) := ∑ e ∈ s, HotChain.mismatch b (v e)

noncomputable def localChance (z : ℝ) (s : Finset J) (v : J → Bool) :=
  z^(localCost s v true) / (z^(localCost s v false)+z^(localCost s v true))

private theorem cost_congr {s : Finset J} {u v : J → Bool} (agree : ∀ e ∈ s, u e = v e) (b : Bool) :
    localCost s u b = localCost s v b := Finset.sum_congr rfl (fun e he => by rw [agree e he])

private theorem local_congr {s : Finset J} {u v : J → Bool} (agree : ∀ e ∈ s, u e = v e) (z : ℝ) :
    localChance z s u = localChance z s v := by simp only [localChance,cost_congr agree]

private theorem extract [DecidableEq J] (z : ℝ) (s : Finset J) (e : J) (he : e ∈ s) (v : J → Bool) :
    localChance z s v = tilt z (z^(localCost (s.erase e) v false)) (z^(localCost (s.erase e) v true)) (v e) := by
  have cost (b : Bool) : localCost s v b = localCost (s.erase e) v b + HotChain.mismatch b (v e) :=
    (Finset.sum_erase_add s _ he).symm
  unfold localChance
  rw [cost true,cost false]
  cases h : v e <;> simp [tilt,HotChain.mismatch,pow_add,mul_comm]

theorem local_one [DecidableEq J] {z : ℝ} (hz : 0 < z) (cold : z ≤ 1) (s : Finset J) (e : J) (he : e ∈ s)
    (u v : J → Bool) (other : ∀ k ∈ s, k ≠ e → u k = v k) :
    |localChance z s u - localChance z s v| ≤ influence z := by
  have agree : ∀ k ∈ s.erase e, u k = v k := fun k hk => other k (Finset.mem_erase.mp hk).2 (Finset.mem_erase.mp hk).1
  rw [extract z s e he u,extract z s e he v,cost_congr agree false,cost_congr agree true]
  exact tilt_any hz cold (pow_pos hz _) (pow_pos hz _) _ _

private theorem hybrid [DecidableEq J] {z : ℝ} (hz : 0 < z) (cold : z ≤ 1) (s changed : Finset J)
    (within : changed ⊆ s) (u v : J → Bool) (agree : ∀ e ∈ s, e ∉ changed → u e = v e) :
    |localChance z s u - localChance z s v| ≤ changed.card*influence z := by
  induction changed using Finset.induction_on generalizing u with
  | empty => simp [local_congr (fun e he => agree e he (by simp)) z]
  | @insert e t fresh ih =>
    let w := Function.update u e (v e)
    have one := local_one hz cold s e (within (Finset.mem_insert_self e t)) u w
      (fun k _ hk => (Function.update_of_ne hk _ _).symm)
    have tail := ih (fun k hk => within (Finset.mem_insert_of_mem hk)) w (by
      intro k hk off
      by_cases eq : k = e
      · subst k; simp [w]
      · rw [show w k = u k from Function.update_of_ne eq _ _]
        exact agree k hk (by simp [eq,off]))
    calc
      _ ≤ |localChance z s u-localChance z s w|+|localChance z s w-localChance z s v| := abs_sub_le _ _ _
      _ ≤ influence z + t.card*influence z := add_le_add one tail
      _ = _ := by rw [Finset.card_insert_of_not_mem fresh,Nat.cast_add,Nat.cast_one]; ring

theorem local_hamming [DecidableEq J] {z : ℝ} (hz : 0 < z) (cold : z ≤ 1) (s : Finset J) (u v : J → Bool) :
    |localChance z s u - localChance z s v| ≤ (s.filter (fun e => u e ≠ v e)).card*influence z := by
  apply hybrid hz cold s _ (Finset.filter_subset _ _) u v
  intro e he notChanged
  by_contra ne
  exact notChanged (Finset.mem_filter.mpr ⟨he,ne⟩)

variable [DecidableEq V]

def other (G : SignedCut.Network V J) (i : V) (e : J) := if G.left e = i then G.right e else G.left e

def vote (G : SignedCut.Network V J) (i : V) (x : V → Bool) (e : J) :=
  if G.negative e then !(x (other G i e)) else x (other G i e)

private theorem symmetric_cost (s a b : Bool) : IsingSignedPatch.edgeCost s a b = IsingSignedPatch.edgeCost s b a := by
  cases s <;> cases a <;> cases b <;> rfl

private theorem nearby_cost (G : SignedCut.Network V J) (loopless : ∀ e, G.left e ≠ G.right e)
    (i : V) (x : V → Bool) (b : Bool) (e : J) (touch : G.left e = i ∨ G.right e = i) :
    SignedCut.cost G (Function.update x i b) e = HotChain.mismatch b (vote G i x e) := by
  change SignedCut.cost G (Function.update x i b) e = IsingSignedPatch.edgeCost (G.negative e) b (x (other G i e))
  by_cases hl : G.left e = i
  · have hr : G.right e ≠ i := fun h => loopless e (hl.trans h.symm)
    have setLeft : Function.update x i b (G.left e) = b := by rw [hl]; exact Function.update_self _ _ _
    simp only [SignedCut.cost,other,if_pos hl,setLeft,Function.update_of_ne hr]
  · have hr := touch.resolve_left hl
    have setRight : Function.update x i b (G.right e) = b := by rw [hr]; exact Function.update_self _ _ _
    simp only [SignedCut.cost,other,if_neg hl,Function.update_of_ne hl,setRight]
    exact symmetric_cost _ _ _

theorem energy_split [Fintype J] [DecidableEq J] (G : SignedCut.Network V J) (loopless : ∀ e, G.left e ≠ G.right e)
    (i : V) (x : V → Bool) (b : Bool) :
    SignedCut.energy G (Function.update x i b) =
      (∑ e ∈ (GibbsPatterns.neighbors G i)ᶜ, SignedCut.cost G x e) + localCost (GibbsPatterns.neighbors G i) (vote G i x) b := by
  let n := GibbsPatterns.neighbors G i
  rw [SignedCut.energy,← Finset.sum_add_sum_compl n,add_comm]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro e he
    have no : ¬ (G.left e = i ∨ G.right e = i) := fun yes => Finset.mem_compl.mp he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩)
    simp only [SignedCut.cost,Function.update_of_ne (not_or.mp no).1,Function.update_of_ne (not_or.mp no).2]
  · exact Finset.sum_congr rfl (fun e he => nearby_cost G loopless i x b e (Finset.mem_filter.mp he).2)

theorem coin_local [Fintype J] [DecidableEq J] (G : SignedCut.Network V J) (loopless : ∀ e, G.left e ≠ G.right e)
    {z : ℝ} (hz : 0 < z) (i : V) (x : V → Bool) :
    (GibbsHeatCoins.coins (SignedCut.energy G) hz).prob i x true = localChance z (GibbsPatterns.neighbors G i) (vote G i x) := by
  simp only [GibbsHeatCoins.coins,energy_split G loopless,pow_add,← mul_add,localChance]
  exact mul_div_mul_left _ _ (pow_pos hz _).ne'

end PhysicalPnp.WarmIsingInfluence
