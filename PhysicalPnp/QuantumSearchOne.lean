import PhysicalPnp.QuantumSearchAdvice
import Mathlib.Data.Fintype.EquivFin

/-! With a single phase query a prior classical record can cover at most
four possible words with perfect readout. Use only squared distances in
the genuine complex query and workspace registers. -/

namespace PhysicalPnp.QuantumSearchOne

open QuantumSearchHybrid (Reader State success pack flip run)

noncomputable section
variable {X K : Type*} [Fintype X] [DecidableEq X] [NormedAddCommGroup K] [InnerProductSpace ℂ K]

omit [DecidableEq X] [InnerProductSpace ℂ K] in
private theorem weight_sum (v : State X K) : (∑i,‖v i‖^2)=‖v‖^2 := (PiLp.norm_sq_eq_of_L2 _ _).symm

private theorem concentrated (r : Reader X K) (i : X) (exactRead : success r 1 i=1)
    (j : X) (diff : j≠i) : run r (some i) 1 j=0 := by
  let u := run r (some i) 1
  have total : (∑k,‖u k‖^2)=1 := by rw [weight_sum,QuantumSearchHybrid.normalized]; norm_num
  have bound := Finset.sum_le_univ_sum_of_nonneg (s:={i,j}) (fun k=>sq_nonneg (‖u k‖))
  rw [total,Finset.sum_pair diff.symm] at bound
  change ‖u i‖^2=1 at exactRead
  apply norm_eq_zero.mp
  change ‖u j‖=0
  nlinarith [norm_nonneg (u j)]

private theorem pair_sum (i j : X) (diff : j≠i) (f : X→ℝ)
    (outside : ∀k,k≠i→k≠j→f k=0) : (∑k,f k)=f i+f j := by
  rw [←Finset.sum_pair diff.symm]
  exact (Finset.sum_subset (Finset.subset_univ _) (fun k _ h=>outside k
    (fun e=>h (by simp [e])) (fun e=>h (by simp [e])))).symm

private theorem separated (r : Reader X K) (i j : X) (diff : j≠i)
    (hi : success r 1 i=1) (hj : success r 1 j=1) :
    ‖run r (some i) 1-run r (some j) 1‖^2=2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  let u := run r (some i) 1
  let v := run r (some j) 1
  change (∑k,‖u k-v k‖^2)=2
  rw [pair_sum i j diff]
  · have v_at_i : v i=0 := concentrated r j hj i diff.symm
    have u_at_j : u j=0 := concentrated r i hi j diff
    change ‖u i‖^2=1 at hi
    change ‖v j‖^2=1 at hj
    rw [v_at_i,u_at_j,sub_zero,zero_sub,norm_neg,hi,hj]
    norm_num
  · intro k ni nj
    have uz : u k=0 := concentrated r i hi k ni
    have vz : v k=0 := concentrated r j hj k nj
    simp [uz,vz]

private theorem flipped_distance (v : State X K) (i j : X) (diff : j≠i) :
    ‖flip i v-flip j v‖^2=4*(‖v i‖^2+‖v j‖^2) := by
  have double (z : K) : ‖z+z‖=2*‖z‖ := by rw [←two_smul ℂ, norm_smul]; norm_num
  rw [PiLp.norm_sq_eq_of_L2,pair_sum i j diff]
  · change ‖(if i=i then -(v i) else v i)-(if i=j then -(v i) else v i)‖^2+
        ‖(if j=i then -(v j) else v j)-(if j=j then -(v j) else v j)‖^2=_
    rw [if_pos rfl,if_neg diff.symm,if_neg diff,if_pos rfl,show -(v i)-v i=-(v i+v i) by abel,
      norm_neg,sub_neg_eq_add,double,double]
    ring
  · intro k ni nj
    simp [QuantumSearchHybrid.flip,pack,ni,nj]

theorem query_weights (r : Reader X K) (i j : X) (diff : j≠i)
    (hi : success r 1 i=1) (hj : success r 1 j=1) : ‖r.start i‖^2+‖r.start j‖^2=1/2 := by
  have eq := separated r i j diff hi hj
  change ‖r.step 0 (flip i r.start)-r.step 0 (flip j r.start)‖^2=2 at eq
  rw [←map_sub,LinearIsometry.norm_map,flipped_distance r.start i j diff] at eq
  linarith

theorem four (r : Reader X K) (C : Finset X) (perfect : ∀x∈C,success r 1 x=1) : C.card≤4 := by
  by_contra! many
  obtain ⟨f⟩ : Nonempty (Fin 5 ↪ ↥C) := Function.Embedding.nonempty_of_card_le (by simpa using many)
  let e := f.trans (Function.Embedding.subtype (fun x=>x∈C))
  let w := fun i : Fin 5=>‖r.start (e i)‖^2
  have pair (i j : Fin 5) (distinct : i≠j) : w i+w j=1/2 :=
    query_weights r _ _ (fun eq=>distinct (e.injective eq).symm) (perfect _ (f i).prop) (perfect _ (f j).prop)
  have known : w 0=1/4 ∧ w 1=1/4 ∧ w 2=1/4 := by
    have a := pair 0 1 (by decide)
    have b := pair 1 2 (by decide)
    have c := pair 2 0 (by decide)
    exact ⟨by linarith,by linarith,by linarith⟩
  have quarter (i : Fin 5) : w i=1/4 := by
    by_cases z : i=0
    · simpa only [z] using known.1
    · linarith [pair i 0 z,known.1]
  have total : (∑i : Fin 5,w i)≤1 := by
    calc
      _ = ∑j∈Finset.univ.map e,‖r.start j‖^2 := by simp [w]
      _ ≤ ∑j : X,‖r.start j‖^2 := Finset.sum_le_univ_sum_of_nonneg (fun j=>sq_nonneg _)
      _ = 1 := by rw [weight_sum,r.unit]; norm_num
  simp only [quarter,Finset.sum_const,Finset.card_univ,Fintype.card_fin] at total
  norm_num at total

theorem records {S : Type*} [Fintype S] [DecidableEq S] (code : X→S) (reader : S→Reader X K)
    (exactRead : ∀x,success (reader (code x)) 1 x=1) : Fintype.card X≤4*Fintype.card S := by
  have cells (s : S) : (Finset.univ.filter (fun x=>code x=s)).card≤4 := by
    apply four (reader s)
    intro x hx
    rw [←(Finset.mem_filter.mp hx).2]
    exact exactRead x
  calc
    Fintype.card X = ∑s : S,(Finset.univ.filter (fun x=>code x=s)).card := by
      classical
      simp only [Finset.card_filter,Finset.sum_comm (s:=Finset.univ (α:=S))]
      simp
    _ ≤ ∑_ : S,4 := Finset.sum_le_sum (fun s _=>cells s)
    _ = _ := by simp [Nat.mul_comm]

end
end PhysicalPnp.QuantumSearchOne
