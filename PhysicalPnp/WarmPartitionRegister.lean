import PhysicalPnp.WarmPartitionDeterministic
import PhysicalPnp.WarmCavityMaterializeBinary
import PhysicalPnp.WarmCavityGraphPinnedSize

/-! The two integers in the deterministic full-partition readout fit in a
polynomial number of binary places, including all d conditional readings. -/

namespace PhysicalPnp.WarmPartitionDeterministic

open WarmCoinSamplerPrefix (pins target)
open WarmPartitionEstimate (resolution)

def rowExponent (d m k : ℕ) := (2*m+12)*(8^7*(resolution d k)^6)+1
def outputExponent (d m k : ℕ) := 2*m + rowExponent d m k*d

theorem row_register (G : Graph d m) (degree : Degree G) (k : ℕ) (i : Fin d) :
    let w := weights G degree k i
    w.1+w.2 ≤ 2^(rowExponent d m k) := by
  let L := WarmCavityMessages.levels (resolution d k)
  let graph := WarmCavityGraph.pinnedGraph G (pins i) (fun _=>false)
  let u : WarmCavityGraph.BoundedNode (WarmIsingInfluence.Free (pins i)) :=
    ⟨(graph,target i),fun j => (WarmCavityGraph.pinned_degree G (pins i) (fun _=>false) j).trans (degree _)⟩
  have cap := WarmCavityMaterialize.native_weight_bound m L u.val
    (WarmCavityGraph.pinned_length G (pins i) (fun _=>false)) u.property
    (WarmCavityGraph.pinned_small G (pins i) (fun _=>false))
  rw [WarmCavityMaterialize.run_bounded_eq L u] at cap
  change WarmCavityMessages.Bounded (2^((2*m+12)*5^L)) (weights G degree k i) at cap
  have depth := WarmCavityMessages.levels_polynomial (resolution d k) (WarmPartitionEstimate.resolution_pos ..)
  have power := Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_left (2*m+12) depth)
  rw [rowExponent,pow_succ,Nat.mul_two]
  exact Nat.add_le_add (cap.1.trans power) (cap.2.trans power)

theorem integers_fit (G : Graph d m) (degree : Degree G) (k : ℕ) :
    let r := integers G degree k
    r.1 ≤ 2^(outputExponent d m k) ∧ r.2 ≤ 2^(outputExponent d m k) := by
  let e := SignedCut.energy G (fun _=>false)
  have bound : e ≤ m := by
    change ∑ i, SignedCut.cost G (fun _=>false) i ≤ m
    calc
      _ ≤ ∑ _ : Fin m, 1 := Finset.sum_le_sum fun _ _ => by
        unfold SignedCut.cost IsingSignedPatch.edgeCost HotChain.mismatch
        split_ifs <;> omega
      _ = _ := by simp
  have four : 4^e ≤ (2:ℕ)^(2*m) := by rw [pow_mul]; exact Nat.pow_le_pow_right (by decide) bound
  have three := (Nat.pow_le_pow_left (by decide : 3≤4) e).trans four
  let w := weights G degree k
  let H := rowExponent d m k
  have off (i : Fin d) : (w i).1 ≤ (w i).1+(w i).2 := Nat.le_add_right _ _
  have prod : (∏ i, ((w i).1+(w i).2)) ≤ 2^(H*d) := by
    rw [pow_mul]
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      Finset.prod_le_prod' (s := Finset.univ) (fun i _ => row_register G degree k i)
  dsimp only [integers,outputExponent]
  rw [pow_add]
  exact ⟨Nat.mul_le_mul three prod, Nat.mul_le_mul four
    ((Finset.prod_le_prod' (s := Finset.univ) fun i _ => off i).trans prod)⟩

end PhysicalPnp.WarmPartitionDeterministic
