import PhysicalPnp.ParityBasisCut
import PhysicalPnp.ParityBasisColumnCost

/-! The exact number of distinguishable labels includes one rejecting
label when any left word lacks an accepting continuation. Both that flag
and target compatibility are determined from the public columns. -/
namespace PhysicalPnp.ParityBasis

open ParityCutRank (Space columnMap word)
open ParityCutStates (live messages)

def reachable (C : Fin t→Word k) (S : Row t) (target : Word k) : Bool :=
  let P := (rankReport C S).plan
  decide ((Dense.run P (Vector.ofFn target)).value=Vector.replicate P.checks false)

private theorem zeroResult (P : Plan n k) (target : Word k) :
    (Dense.run P (Vector.ofFn target)).value=Vector.replicate P.checks false ↔
    P.syndrome target=zero P.checks := by
  have eq := Dense.run_eq P (Vector.ofFn target)
  rw [Dense.read_ofFn] at eq
  constructor
  · intro h; rw [←eq,h]; funext j; simp [Dense.read,zero]
  · intro h
    apply Vector.ext
    intro j hj
    simpa [Dense.read,zero] using congrFun (eq.trans h) ⟨j,hj⟩

theorem reachable_iff (C : Fin t→Word k) (S : Row t) (target : Word k) :
    reachable C S target=true ↔ word k target∈LinearMap.range (columnMap (masked C S)) := by
  rw [reachable,decide_eq_true_eq,zeroResult,rankReport_plan C S,build_consistent_iff]
  constructor
  · rintro ⟨x,rfl⟩; exact ⟨_,(coordinateRows_map C S x).symm⟩
  · rintro ⟨x,eq⟩
    obtain ⟨u,rfl⟩ := (word t).surjective x
    exact ⟨u,(word k).injective ((coordinateRows_map C S u).trans eq)⟩

theorem target_iff (C : Fin t→Word k) (S T : Row t) (target : Word k) :
    reachable C (S∪T) target=true ↔ ∃ x y,columnMap (masked C S) x+columnMap (masked C T) y=word k target := by
  rw [reachable_iff,range_union,Submodule.mem_sup]
  constructor
  · rintro ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,eq⟩; exact ⟨x,y,eq⟩
  · rintro ⟨x,y,eq⟩; exact ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,eq⟩

private theorem left_count (C : Fin t→Word k) (S : Row t) :
    (Finset.univ.image (columnMap (masked C S))).card=2^subrank C S := by
  classical
  let L := columnMap (masked C S)
  let e : ↥(Finset.univ.image L) ≃ LinearMap.range L :=
    Equiv.subtypeEquivRight (fun y=>by simp [LinearMap.mem_range])
  rw [←Fintype.card_coe,Fintype.card_congr e,Module.card_eq_pow_finrank (K:=ZMod 2),
    ZMod.card,subrank_eq_finrank_range]

private theorem dead_iff (C : Fin t→Word k) (S T : Row t) (target : Space k)
    (hit : ∃ x y,columnMap (masked C S) x+columnMap (masked C T) y=target) :
    (∃x,columnMap (masked C S) x∉live (columnMap (masked C S)) (fun y=>target-columnMap (masked C T) y)) ↔
      cutRank C S T<subrank C S := by
  let L := columnMap (masked C S)
  let liveSet := live L (fun y=>target-columnMap (masked C T) y)
  let all := Finset.univ.image L
  have sub : liveSet⊆all := Finset.inter_subset_left
  have strict : (∃x,L x∉liveSet) ↔ liveSet.card<all.card := by
    constructor
    · rintro ⟨x,h⟩
      exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).2
        ⟨L x,Finset.mem_image_of_mem L (Finset.mem_univ x),h⟩)
    · intro h
      by_contra! incl
      have rev : all⊆liveSet := by rintro y hy; obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy; exact incl x
      exact (not_lt_of_ge (Finset.card_le_card rev)) h
  exact strict.trans (by rw [show liveSet.card=2^(cutRank C S T) from live_count C S T target hit,
    show all.card=2^(subrank C S) from left_count C S,Nat.pow_lt_pow_iff_right (by decide : 1<2)])

def messageNumber (C : Fin t→Word k) (S T : Row t) (target : Word k) : ℕ :=
  if reachable C (S∪T) target then
    let w := cutRank C S T
    2^w+(if w<subrank C S then 1 else 0)
  else 1

theorem exact_messages (C : Fin t→Word k) (S T : Row t) (target : Word k) :
    (messages (columnMap (masked C S)) (fun y=>word k target-columnMap (masked C T) y)).card=
      messageNumber C S T target := by
  rw [ParityCutStates.message_count]
  by_cases ok : reachable C (S∪T) target=true
  · have h := (target_iff C S T target).1 ok
    rw [live_count C S T _ h,if_congr (dead_iff C S T _ h) rfl rfl]
    simp [messageNumber,ok]
  · have miss := fun hit=>(ok ((target_iff C S T target).2 hit))
    have empty := ParityCutRank.incompatible _ _ _ miss
    simp [empty,messageNumber,ok]

end PhysicalPnp.ParityBasis
