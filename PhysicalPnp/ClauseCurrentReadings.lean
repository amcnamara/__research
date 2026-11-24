import PhysicalPnp.ClauseCurrentHistogram

/-! On the same uniformly weighted affine layouts, one specified three-edge
reading distinguishes the two calibration graphs. An initial Hunter tree
cannot distinguish them even with arbitrary choice of its fourteen links. -/
namespace PhysicalPnp.ClauseCurrent.Rings.Histogram

def triple : List (Wires×Current) := [(inner 0,off),(inner 1,off),(link 1,off)]

private def parityBit (star : Bool) (e : Wires) (w : Bits) := ClauseWalsh.parity (mask star e) w

private theorem third_component (b side : Bool) : Nat.card (Probe b triple side)=(if b then 8 else 16) := by
  let pred := fun w : Bits=> (parityBit b (inner 0) w = false ∧ parityBit b (inner 1) w=false ∧
    parityBit b (link 1) w = false)
  let eq : Probe b triple side ≃ {w:Bits // pred w} :=
    Equiv.subtypeEquivRight (fun w=>by cases side <;> simp [pred,triple,component,off,parityBit])
  rw [Nat.card_congr eq,Nat.card_eq_fintype_card,Fintype.card_subtype]
  dsimp only [pred]
  cases b <;> set_option maxRecDepth 12000 in decide +kernel

theorem triple_count (b : Bool) : Nat.card (observed b triple)=(if b then 64 else 256) := by
  rw [Nat.card_congr (sampleEquiv b triple),Nat.card_prod,third_component,third_component]
  cases b <;> rfl

theorem triple_frequency (b : Bool) : (Nat.card (observed b triple):ℚ)/Nat.card (observed b []) =
    if b then 1/64 else 1/16 := by
  rw [triple_count,affine_count]; cases b <;> norm_num

/-- Signed Hunter initial score, on the actual event that a monitored edge
has the forbidden zero current. Every spanning tree is covered by the
distinct-endpoint and length hypotheses. -/
noncomputable def treeScore (b : Bool) (edges : List (Wires×Wires)) : ℤ :=
  (Nat.card (observed b []):ℤ) -
    ((graph (route b)).edges.map (fun e=>(Nat.card (observed b [(e,off)]):ℤ))).sum +
    (edges.map (fun p=>(Nat.card (observed b [(p.1,off),(p.2,off)]):ℤ))).sum

theorem initial_score (b : Bool) (edges : List (Wires×Wires)) (size : edges.length=14)
    (distinct : ∀p∈edges,p.1≠p.2) : treeScore b edges= -7680 := by
  have one : ((graph (route b)).edges.map (fun e=>(Nat.card (observed b [(e,off)]):ℤ))).sum=15*1024 := by
    simp [single_count,List.map_const',List.sum_replicate, (census (route b)).1]
  have pair : edges.map (fun p=>(Nat.card (observed b [(p.1,off),(p.2,off)]):ℤ)) = List.replicate edges.length 256 := by
    rw [←List.map_const']
    exact List.map_congr_left (fun p hp=>by simp only [pair_count b _ _ (distinct p hp)]; norm_num)
  rw [treeScore,affine_count,one,pair,size,List.sum_replicate]
  norm_num

end PhysicalPnp.ClauseCurrent.Rings.Histogram
