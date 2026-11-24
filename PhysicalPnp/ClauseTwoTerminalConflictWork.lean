import PhysicalPnp.ClauseTwoTerminalConflict

/-! The recursion pays only for actually visited branches. Every forbidden
rail in a split is present in a witnessed relaxed solution. If its deletion
leaves any solutions, translation by a suitable even subgraph injects them
into the complementary half of the parent fiber. -/
namespace PhysicalPnp.ClauseTwoTerminal.Conflict

open scoped symmDiff

/-- Mathematical fiber only. The search uses ordinary graph paths. -/
def relaxed (P : Public) (a : Mask P) : Finset (Mask P) :=
  Finset.univ.filter fun u=>u⊆a ∧ flux P u=P.target

@[simp] theorem mem_relaxed (P : Public) (a u : Mask P) :
    u∈relaxed P a ↔ u⊆a ∧ flux P u=P.target := by simp [relaxed]

theorem mass_half (P : Public) (a u : Mask P) (hu : u∈relaxed P a) (e : Rail P) (on : e∈u) :
    2*(relaxed P (a.erase e)).card≤(relaxed P a).card := by
  let small:=relaxed P (a.erase e)
  by_cases empty:small=∅
  · change 2*small.card≤_; simp [empty]
  obtain ⟨v,hv⟩:=Finset.nonempty_iff_ne_empty.mpr empty
  have vs := (mem_relaxed P (a.erase e) v).mp hv
  have us := (mem_relaxed P a u).mp hu
  let d := u ∆ v
  have subD : d⊆a := by
    intro z hz
    rcases Finset.mem_symmDiff.mp hz with h|h
    · exact us.1 h.1
    · exact Finset.mem_of_mem_erase (vs.1 h.1)
  have even : flux P d=∅ := by simp [d,flux_add,us.2,vs.2]
  have active : e∈d := by
    have off : e∉v := (Finset.subset_erase.mp vs.1).2
    simp [d,Finset.mem_symmDiff,on,off]
  let shift (x : Mask P) := d ∆ x
  have inj : Function.Injective shift := by
    intro x y eq; simpa [shift] using congrArg (fun z : Mask P=>d ∆ z) eq
  have sub : small∪small.image shift⊆relaxed P a := by
    intro z hz
    rcases Finset.mem_union.mp hz with left|right
    · obtain ⟨h,eq⟩:=(mem_relaxed P (a.erase e) z).mp left
      exact (mem_relaxed ..).mpr ⟨h.trans (Finset.erase_subset ..),eq⟩
    · obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp right
      obtain ⟨xs,eq⟩:=(mem_relaxed P (a.erase e) x).mp hx
      refine (mem_relaxed ..).mpr ⟨?_,by simp [shift,flux_add,even,eq]⟩
      intro j hj; rcases Finset.mem_symmDiff.mp hj with h|h
      · exact subD h.1
      · exact Finset.mem_of_mem_erase (xs h.1)
  have apart : Disjoint small (small.image shift) := by
    rw [Finset.disjoint_left]
    intro z hz hs
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hs
    have left := (Finset.subset_erase.mp ((mem_relaxed P (a.erase e) x).mp hx).1).2
    have right := (Finset.subset_erase.mp ((mem_relaxed P (a.erase e) (shift x)).mp hz).1).2
    exact right (Finset.mem_symmDiff.mpr (Or.inl ⟨active,left⟩))
  have bound:=Finset.card_le_card sub
  simpa only [Finset.card_union_of_disjoint apart,Finset.card_image_of_injective _ inj,two_mul,small] using bound

def nodeBound (P : Public) := 200*(P.width+1)^2*(P.switches.length+1)^3

private theorem inspect_work (P : Public) (a : Mask P) : (inspect P a).work≤nodeBound P := by
  have old:=(route_work P a).2
  change _ + 12*(P.switches.length+1)^2≤_
  have small : (P.switches.length+1)^2 ≤ (P.width+1)^2*(P.switches.length+1)^3 := by
    calc
      _ ≤ (P.switches.length+1)^3 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
  unfold nodeBound
  nlinarith only [old,small,Nat.zero_le ((P.width+1)^2*(P.switches.length+1)^3)]

private theorem first_nodes (x : Result P) (y : Unit→Result P) : (first x y).nodes≤x.nodes+(y ()).nodes := by
  unfold first; split <;> simp

private theorem first_bound (x : Result P) (y : Unit→Result P) (k : ℕ)
    (a : x.work≤x.nodes*k) (b : (y ()).work≤(y ()).nodes*k) :
    (first x y).work≤(first x y).nodes*k := by
  unfold first; split
  · exact a
  · dsimp only; rw [Nat.add_mul]; exact Nat.add_le_add a b

private theorem charged_node (P : Public) (q : Job (Decision P)) (unit : ℕ) (base : q.work≤unit)
    (next : Fin P.switches.length→Result P) (ht : ∀j,(next j).work≤(next j).nodes*unit) :
    let z := bill q (match q.value with
      | .reject => leaf none | .witness u => leaf (some u) | .conflict i => next i)
    z.work≤z.nodes*unit := by
  rcases q with ⟨kind,probes,work⟩
  cases kind <;> simp only [bill,leaf,Nat.add_zero,Nat.one_mul,Nat.add_mul] <;>
    first | exact base | exact Nat.add_le_add base (ht _)

private theorem node_budget (P : Public) (a : Mask P) (next : Fin P.switches.length→Result P)
    (ht : ∀j,(next j).work≤(next j).nodes*nodeBound P) : (node P a next).work≤(node P a next).nodes*nodeBound P :=
  charged_node P (inspect P a) _ (inspect_work P a) next ht

theorem indexed (P : Public) (k : ℕ) (a : Mask P) : (run P k a).work≤(run P k a).nodes*nodeBound P := by
  induction k generalizing a with
  | zero =>
    rw [run]
    apply node_budget
    intro j
    exact Nat.zero_le _
  | succ k ih =>
    rw [run]
    apply node_budget
    intro i
    apply first_bound
    · exact ih _
    · exact ih _

theorem binary_nodes (P : Public) (k : ℕ) (a : Mask P) : (run P k a).nodes+1≤2^(k+1) := by
  induction k generalizing a with
  | zero => cases kind:(inspect P a).value <;> simp [run,node,kind,bill,leaf]
  | succ k ih =>
    cases kind:(inspect P a).value with
    | reject | witness =>
      simp only [run,node,kind,bill,leaf,Nat.add_zero]
      exact Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤k+1+1)
    | conflict i =>
      have left:=ih (a.erase (i,false))
      have right:=ih (a.erase (i,true))
      have merged:=first_nodes (run P k (a.erase (i,false))) (fun _=>run P k (a.erase (i,true)))
      simp only [run,node,kind,bill,pow_succ 2 (k+1)]
      omega

/-- Empty fibers account for one failed search. A nonempty fiber of size N
pays for at most 4N−1 searches, including its disconnected children. -/
theorem affine_nodes (P : Public) (k : ℕ) (a : Mask P) :
    (run P k a).nodes+1 ≤ max 2 (4*(relaxed P a).card) := by
  induction k generalizing a with
  | zero => cases kind:(inspect P a).value <;> simp [run,node,kind,bill,leaf]
  | succ k ih =>
    cases kind:(inspect P a).value with
    | reject | witness => simp [run,node,kind,bill,leaf]
    | conflict i =>
      obtain ⟨u,_,sub,eq,left,right⟩:=inspect_conflict P a i kind
      have inside: u∈relaxed P a := (mem_relaxed ..).mpr ⟨sub,eq⟩
      have pos:=Finset.card_pos.mpr (show (relaxed P a).Nonempty from ⟨u,inside⟩)
      have L:=mass_half P a u inside (i,false) left
      have R:=mass_half P a u inside (i,true) right
      have firstHalf:=ih (a.erase (i,false))
      have secondHalf:=ih (a.erase (i,true))
      have merged:=first_nodes (run P k (a.erase (i,false))) (fun _=>run P k (a.erase (i,true)))
      simp only [run,node,kind,bill]
      omega

end PhysicalPnp.ClauseTwoTerminal.Conflict
