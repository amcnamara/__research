import PhysicalPnp.WarmCavityGraphTree
import PhysicalPnp.WarmCavityMessagesReadout
import PhysicalPnp.WarmIsingInfluence

/-! Compile a public pin pattern into positive fields on the free sites.
Fully fixed bonds supply an explicit common multiplier. The odds on every
addressed free spin agree with its original Gibbs probability. -/

namespace PhysicalPnp.WarmCavityGraph

open WarmIsingInfluence (Free pinnedEnergy extend)

variable {V : Type*} [DecidableEq V]

def emitted (G : SignedCut.Network V J) (pins : Finset V) (fixed : Spins V) (e : J) :
    Graph (Free pins) :=
  if hl : G.left e ∈ pins then
    if hr : G.right e ∈ pins then []
    else [.field ⟨G.right e,hr⟩ (edgeField (G.negative e) (fixed (G.left e)))]
  else if hr : G.right e ∈ pins then [.field ⟨G.left e,hl⟩ (edgeField (G.negative e) (fixed (G.right e)))]
  else [.bond ⟨G.left e,hl⟩ ⟨G.right e,hr⟩ (G.negative e)]

def frozen (G : SignedCut.Network V J) (pins : Finset V) (fixed : Spins V) (e : J) : ℚ :=
  if G.left e∈pins ∧ G.right e∈pins then bondWeight (G.negative e) (fixed (G.left e)) (fixed (G.right e))
  else 1

def pinnedGraph (G : SignedCut.Network V (Fin m)) (pins : Finset V) (fixed : Spins V) :
    Graph (Free pins) := (List.ofFn (emitted G pins fixed)).flatten

private theorem bond_scale (s a b : Bool) :
    (bondWeight s a b:ℚ) = 4*(3/4:ℚ)^IsingSignedPatch.edgeCost s a b := by
  cases s <;> cases a <;> cases b <;> norm_num [bondWeight,IsingSignedPatch.edgeCost,HotChain.mismatch]

theorem emitted_weight (G : SignedCut.Network V J) (pins : Finset V) (fixed : Spins V) (e : J)
    (x : Spins (Free pins)) : weight (emitted G pins fixed e) x * frozen G pins fixed e =
      4*(3/4:ℚ)^SignedCut.cost G (extend pins fixed x) e := by
  rw [SignedCut.cost,← bond_scale]
  by_cases hl : G.left e∈pins <;> by_cases hr : G.right e∈pins <;>
    simp [emitted,frozen,hl,hr,weight,Term.value,extend,bondWeight_comm]

theorem emitted_degree (G : SignedCut.Network V J) (pins : Finset V) (fixed : Spins V) (e : J)
    (i : Free pins) : degree (emitted G pins fixed e) i ≤
      if G.left e=i.val ∨ G.right e=i.val then 1 else 0 := by
  by_cases hl : G.left e∈pins <;> by_cases hr : G.right e∈pins <;>
    simp [emitted,hl,hr,degree]
  by_cases a : G.left e=i.val <;> by_cases b : G.right e=i.val <;>
    simp [incidence,classify,Subtype.ext_iff,a,b]

private theorem flatten_weight (L : List (Graph A)) (x : Spins A) :
    weight L.flatten x = (L.map (fun G => weight G x)).prod := by
  induction L with
  | nil => rfl
  | cons l L ih => simpa only [List.flatten_cons,weight,List.map_append,List.prod_append,
      List.map_cons,List.prod_cons] using congrArg (weight l x * ·) ih

private theorem flatten_degree [DecidableEq A] (L : List (Graph A)) (v : A) :
    degree L.flatten v = (L.map (fun G => degree G v)).sum := by
  induction L with
  | nil => rfl
  | cons l L ih => simpa only [List.flatten_cons,degree,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons] using congrArg (degree l v + ·) ih

theorem pinned_weight (G : SignedCut.Network V (Fin m)) (pins : Finset V) (fixed : Spins V)
    (x : Spins (Free pins)) :
    weight (pinnedGraph G pins fixed) x * (∏ e,frozen G pins fixed e) =
      4^m * (3/4:ℚ)^pinnedEnergy G pins fixed x := by
  simp only [pinnedGraph,flatten_weight,List.map_ofFn,List.prod_ofFn,Function.comp_apply]
  rw [← Finset.prod_mul_distrib]
  simp only [emitted_weight,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← Finset.prod_pow_eq_pow_sum,pinnedEnergy,SignedCut.energy]

theorem pinned_degree (G : SignedCut.Network V (Fin m)) (pins : Finset V) (fixed : Spins V)
    (i : Free pins) : degree (pinnedGraph G pins fixed) i ≤ (GibbsPatterns.neighbors G i.val).card := by
  rw [pinnedGraph,flatten_degree,List.map_ofFn,List.sum_ofFn]
  simpa only [Function.comp_apply,GibbsPatterns.neighbors,Finset.card_filter] using
    Finset.sum_le_sum (s:=Finset.univ) (fun e _ => emitted_degree G pins fixed e i)

def multiplier (G : SignedCut.Network V (Fin m)) (pins : Finset V) (fixed : Spins V) : ℚ :=
  4^m/(∏ e,frozen G pins fixed e)

private theorem frozen_pos (G : SignedCut.Network V J) (pins : Finset V) (fixed : Spins V) (e : J) :
    0 < frozen G pins fixed e := by
  dsimp only [frozen]
  split
  · exact_mod_cast bondWeight_pos ..
  · exact zero_lt_one

theorem multiplier_pos (G : SignedCut.Network V (Fin m)) (pins : Finset V) (fixed : Spins V) :
    0 < multiplier G pins fixed :=
  div_pos (by positivity) (Finset.prod_pos (fun e _ => frozen_pos _ _ _ e))

theorem pinned_weight_scale (G : SignedCut.Network V (Fin m)) (pins : Finset V) (fixed : Spins V)
    (x : Spins (Free pins)) :
    weight (pinnedGraph G pins fixed) x = multiplier G pins fixed * (3/4:ℚ)^pinnedEnergy G pins fixed x := by
  have h := pinned_weight G pins fixed x
  have pos : 0 < ∏ e,frozen G pins fixed e := Finset.prod_pos (fun e _ => frozen_pos _ _ _ e)
  unfold multiplier
  rw [div_mul_eq_mul_div,eq_div_iff pos.ne']
  exact h

variable [Fintype V]

theorem sector_event (G : Graph V) (i : V) (b : Bool) :
    (∑ x,if x i=b then weight G x else 0) = sector G i b := by
  have site (c : Bool) (y) : (Equiv.funSplitAt i Bool).symm (c,y) i = c := by
    simp [Equiv.funSplitAt_symm_apply]
  rw [← (Equiv.funSplitAt i Bool).symm.sum_comp,Fintype.sum_prod_type,Fintype.sum_bool]
  cases b <;> simp [sector,site]

theorem total_sectors (G : Graph V) (i : V) : total G = sector G i true + sector G i false := by
  rw [total,← (Equiv.funSplitAt i Bool).symm.sum_comp,Fintype.sum_prod_type,Fintype.sum_bool]
  rfl

theorem zero_probability (G : Graph V) (i : V) :
    1/(1+odds G i) = (∑ x,if x i=false then weight G x else 0)/total G := by
  rw [sector_event,total_sectors,odds]
  rw [one_add_div (sector_pos G i false).ne',one_div_div,add_comm]

theorem pinned_zero_rat (G : SignedCut.Network V (Fin m)) (pins : Finset V) (fixed : Spins V)
    (i : Free pins) : 1/(1+odds (pinnedGraph G pins fixed) i) =
      GibbsPatterns.probability (pinnedEnergy G pins fixed) (3/4:ℚ) (fun x => x i=false) := by
  classical
  rw [zero_probability,total]
  simp_rw [pinned_weight_scale]
  rw [← Finset.mul_sum]
  have num : (∑ x,if x i=false then multiplier G pins fixed*(3/4:ℚ)^pinnedEnergy G pins fixed x else 0) =
      multiplier G pins fixed * GibbsPatterns.mass (pinnedEnergy G pins fixed) (3/4:ℚ) (fun x => x i=false) := by
    rw [GibbsPatterns.mass,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    split <;> simp_all
  rw [num,mul_div_mul_left _ _ (multiplier_pos G pins fixed).ne']
  simp [GibbsPatterns.probability,GibbsPatterns.mass]

theorem pinned_zero (G : SignedCut.Network V (Fin m)) (pins : Finset V) (fixed : Spins V)
    (i : Free pins) : ((1/(1+odds (pinnedGraph G pins fixed) i) : ℚ):ℝ) =
      GibbsPatterns.probability (pinnedEnergy G pins fixed) (3/4:ℝ) (fun x => x i=false) := by
  classical
  rw [pinned_zero_rat]
  simp [GibbsPatterns.probability,GibbsPatterns.mass,apply_ite Rat.cast]
  norm_num

theorem pinned_error (G : SignedCut.Network V (Fin m)) (degreeBound : ∀ v, (GibbsPatterns.neighbors G v).card≤4)
    (pins : Finset V) (fixed : Spins V) (i : Free pins) (K : ℕ) (positive : 0<K) :
    let w := evaluate (pinnedGraph G pins fixed) (fun j => (pinned_degree G pins fixed j).trans (degreeBound _))
      i (WarmCavityMessages.levels K)
    |(w.1:ℚ)/(w.1+w.2) - GibbsPatterns.probability (pinnedEnergy G pins fixed) (3/4:ℚ) (fun x => x i=false)| ≤ 1/K := by
  rw [← pinned_zero_rat]
  exact WarmCavityMessages.rational_zero_error (boundedTree (Free pins)) branching
    (fun u => ⟨(remove u.val.2 u.val.1).field.off_pos,(remove u.val.2 u.val.1).field.on_pos⟩)
    (fun u => odds u.val.1 u.val.2) (fun u => odds_pos ..) bounded_recursion K positive _

end PhysicalPnp.WarmCavityGraph
