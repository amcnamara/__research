import PhysicalPnp.IsingFanoAlignment

/-! Exactly how much of the Fano frame can survive in the correlations of a
classical binary ensemble when each off-diagonal entry is attenuated equally. -/

namespace PhysicalPnp.IsingFanoVisibility

open IsingFano (Reading Point coeff gram)
open QuadraticPhase (sign)
open IsingParityWitness (moment)
open IsingFanoAlignment (score)

def inner (i j : Reading) : ℤ := ∑ p,coeff i p*coeff j p

private theorem entries : ∀ i j : Reading,
    (i=j → inner i j=3) ∧ (i≠j → inner i j=1 ∨ inner i j= -1) := by decide +kernel

noncomputable def table (v : ℝ) (i j : Reading) := if i=j then 1 else v*(inner i j:ℝ)/3

theorem full_table (i j : Reading) : table 1 i j=(gram i j:ℝ) := by
  by_cases h : i=j
  · subst j; simp [table,IsingFano.diagonal]
  · simp [table,h,gram,inner]

private theorem score_entries (M : Reading→Reading→ℝ) :
    score M=∑ i,∑ j,(inner i j:ℝ)*M i j := by
  simp only [score,IsingParityWitness.form,inner,Int.cast_sum,Int.cast_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem score_table (v : ℝ) : score (table v)=84+252*v := by
  have term (i j : Reading) : (inner i j:ℝ)*table v i j=(if i=j then 3-v/3 else 0)+v/3 := by
    by_cases h : i=j
    · simp [table,h,(entries j j).1 rfl]
    · rcases (entries i j).2 h with e|e <;> simp [table,h,e]
      ring
  rw [score_entries]
  simp [term,Finset.sum_add_distrib,IsingFano.Reading,Fintype.card_prod]
  ring

theorem visibility_bound {S : Type*} [Fintype S] (p : S→ℝ) (obs : S→Reading→Bool)
    (pos : ∀ s,0≤p s) (norm : ∑ s,p s=1) {v : ℝ} (law : moment p obs=table v) : v≤6/7 := by
  have h := IsingFanoAlignment.law_bound p obs pos norm
  rw [law,score_table] at h
  linarith

/-- Read the signs of a uniformly chosen column of the Gram matrix. -/
def rounded (s i : Reading) := decide (inner s i<0)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem rounded_sum : ∀ i j : Reading,
    (∑ s : Reading,sign (rounded s i)*sign (rounded s j))=
    8*inner i j+(if i=j then 4 else 0) := by decide +kernel

/-- The 28 distinct nonconstant five-bit Walsh characters have identity moments. -/
def white (s : Fin 32) (i : Reading) : Bool :=
  let mask := (IsingFanoCharges.number i).val+1
  (mask.testBit 0 && s.val.testBit 0) ^^ (mask.testBit 1 && s.val.testBit 1) ^^
    (mask.testBit 2 && s.val.testBit 2) ^^ (mask.testBit 3 && s.val.testBit 3) ^^
    (mask.testBit 4 && s.val.testBit 4)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem white_sum : ∀ i j : Reading, (∑ s : Fin 32,sign (white s i)*sign (white s j))=
    if i=j then 32 else 0 := by decide +kernel

abbrev Seed := Reading ⊕ Fin 32

def obs : Seed→Reading→Bool := Sum.elim rounded white

noncomputable def mass (v : ℝ) : Seed→ℝ := Sum.elim (fun _ => v/24) (fun _ => (6-7*v)/192)

theorem nonnegative {v : ℝ} (lo : 0≤v) (hi : v≤6/7) (s : Seed) : 0≤mass v s := by
  rcases s with a|a <;> simp [mass] <;> linarith

theorem normalized (v : ℝ) : ∑ s,mass v s=1 := by
  rw [Fintype.sum_sum_type]
  simp [mass,IsingFano.Reading,Fintype.card_prod]
  ring

theorem realizes (v : ℝ) : moment (mass v) obs=table v := by
  funext i j
  have r := congrArg (fun z : ℤ => (z:ℝ)) (rounded_sum i j)
  have w := congrArg (fun z : ℤ => (z:ℝ)) (white_sum i j)
  push_cast at r w
  simp only [moment,Fintype.sum_sum_type,mass,obs,Sum.elim_inl,Sum.elim_inr,mul_assoc,← Finset.mul_sum]
  rw [r,w]
  by_cases h : i=j
  · subst j; norm_num [table,(entries i i).1 rfl]; ring
  · norm_num [table,h]; ring

/-- Arbitrary finite hidden variables are allowed. The construction uses at
most 60 seeds, and only the 28 rounded columns carry weight at the endpoint. -/
theorem realizable_iff {v : ℝ} (lo : 0≤v) :
    (∃ (n : ℕ) (p : Fin n→ℝ) (a : Fin n→Reading→Bool),
      (∀ s,0≤p s) ∧ (∑ s,p s=1) ∧ moment p a=table v) ↔ v≤6/7 := by
  constructor
  · rintro ⟨n,p,a,pos,norm,law⟩
    exact visibility_bound p a pos norm law
  · intro hi
    let e := Fintype.equivFin Seed
    refine ⟨_,(mass v) ∘ e.symm, obs ∘ e.symm,fun s => nonnegative lo hi _,?_,?_⟩
    · exact (e.symm.sum_comp (mass v)).trans (normalized v)
    · funext i j
      exact (e.symm.sum_comp (fun s => mass v s*(sign (obs s i):ℝ)*(sign (obs s j):ℝ))).trans
        (congrFun (congrFun (realizes v) i) j)

/-- The true distance in maximum off-diagonal entry error is exactly 1/21,
even when individual errors are allowed to have arbitrary signs. -/
theorem accuracy_floor {S : Type*} [Fintype S] (p : S→ℝ) (a : S→Reading→Bool)
    (pos : ∀ s,0≤p s) (norm : ∑ s,p s=1) (ε : ℝ)
    (error : ∀ i j,i≠j → |moment p a i j-table 1 i j|≤ε) : 1/21≤ε := by
  have term (i j : Reading) : (inner i j:ℝ)*(table 1 i j-moment p a i j)≤
        (if i=j then -ε else 0)+ε := by
    by_cases h : i=j
    · subst j; simp [table,IsingParityWitness.moment_diag p a norm]
    · have both := abs_le.mp (error i j h)
      rcases (entries i j).2 h with e|e <;> simp [h,e] <;> linarith
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun j _ => term i j))
  simp only [mul_sub,Finset.sum_sub_distrib] at bound
  rw [← score_entries,← score_entries,score_table] at bound
  simp [Finset.sum_add_distrib,IsingFano.Reading,Fintype.card_prod] at bound
  linarith only [bound,IsingFanoAlignment.law_bound p a pos norm]

theorem accuracy_attained (i j : Reading) (different : i≠j) :
    |moment (mass (6/7)) obs i j-table 1 i j|=1/21 := by
  rw [realizes]
  rcases (entries i j).2 different with e|e <;> norm_num [table,different,e]

section Agreement

variable {S : Type*} [Fintype S]

noncomputable def agree (p : S→ℝ) (a : S→Reading→Bool) (i j : Reading) :=
  ∑ s,if a s i=a s j then p s else 0

theorem agree_eq (p : S→ℝ) (a : S→Reading→Bool) (norm : ∑ s,p s=1) (i j : Reading) :
    agree p a i j=(1+moment p a i j)/2 := by
  have term (s : S) : 2*(if a s i=a s j then p s else 0)=
      p s + p s*(sign (a s i):ℝ)*(sign (a s j):ℝ) := by
    cases hi : a s i <;> cases hj : a s j <;> simp [sign] <;> ring
  have sum := Finset.sum_congr (rfl : (Finset.univ : Finset S)=Finset.univ) (fun s _ => term s)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,norm] at sum
  change 2*agree p a i j=1+moment p a i j at sum
  linarith

private theorem agree_error (p : S→ℝ) (a : S→Reading→Bool) (norm : ∑ s,p s=1) (i j : Reading) :
    |agree p a i j-(1+table 1 i j)/2|=|moment p a i j-table 1 i j|/2 := by
  rw [agree_eq p a norm]
  rw [show (1+moment p a i j)/2-(1+table 1 i j)/2=(moment p a i j-table 1 i j)/2 by ring,abs_div]
  norm_num

theorem agreement_witness (p : S→ℝ) (a : S→Reading→Bool)
    (pos : ∀ s,0≤p s) (norm : ∑ s,p s=1) :
    ∃ i j,i≠j ∧ 1/42≤|agree p a i j-(1+table 1 i j)/2| := by
  let off := (Finset.univ : Finset Reading).offDiag
  let err := fun q : Reading×Reading => |moment p a q.1 q.2-table 1 q.1 q.2|
  have nz : off.Nonempty := ⟨((0,0),(0,1)),Finset.mem_offDiag.mpr
    ⟨Finset.mem_univ _,Finset.mem_univ _,by decide⟩⟩
  obtain ⟨⟨i,j⟩,inside,largest⟩ := Finset.exists_max_image off err nz
  have bound := accuracy_floor p a pos norm (err (i,j)) (fun u v h => largest (u,v)
    (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,h⟩))
  refine ⟨i,j,(Finset.mem_offDiag.mp inside).2.2,?_⟩
  rw [agree_error p a norm]
  dsimp only [err] at bound
  linarith

theorem agreement_attained (i j : Reading) (different : i≠j) :
    |agree (mass (6/7)) obs i j-(1+table 1 i j)/2|=1/42 := by
  rw [agree_error _ _ (normalized _),accuracy_attained i j different]
  norm_num

end Agreement

noncomputable def quadratic (a : Reading→ℝ) (M : Reading→Reading→ℝ) :=
  ∑ i, ∑ j,a i*M i j*a j

theorem quadratic_mix (a : Reading→ℝ) (v : ℝ) :
    quadratic a (table v)=v*quadratic a (fun i j => (gram i j:ℝ))+(1-v)*∑ i,(a i)^2 := by
  have entry (i j : Reading) : a i*table v i j*a j=
      v*(a i*(gram i j:ℝ)*a j)+(if i=j then (1-v)*(a i)^2 else 0) := by
    rw [← full_table]
    by_cases h : i=j <;> simp [table,h] <;> ring
  simp [quadratic,entry,Finset.sum_add_distrib,Finset.mul_sum]

theorem strict_variance {v : ℝ} (lo : 0≤v) (hi : v<1) (a : Reading→ℝ) (nonzero : ∃ i,a i≠0) :
    0<quadratic a (table v) := by
  obtain ⟨i,hi'⟩ := nonzero
  have pos : 0<∑ j,(a j)^2 := (sq_pos_of_ne_zero hi').trans_le
    (Finset.single_le_sum (f:=fun j : Reading => (a j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  rw [quadratic_mix]
  exact add_pos_of_nonneg_of_pos (mul_nonneg lo (IsingFanoCharges.psd a)) (mul_pos (by linarith) pos)

theorem all_odd {v : ℝ} (lo : 0≤v) (hi : v≤1) (c : Reading→ℤ) (odd : Odd (∑ i,c i)) :
    1≤IsingParityWitness.form c (table v) := by
  have nonzero : ∃ i,c i≠0 := by
    by_contra! zero
    simp [zero] at odd
  obtain ⟨i,ne⟩ := nonzero
  have one : (1:ℝ)≤∑ j,(c j:ℝ)^2 := by
    have hi' : (1:ℤ)≤(c i)^2 := by have := sq_pos_of_ne_zero ne; omega
    exact (show (1:ℝ)≤(c i:ℝ)^2 by exact_mod_cast hi').trans
      (Finset.single_le_sum (f:=fun j : Reading => (c j:ℝ)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  change 1≤quadratic (fun i => (c i:ℝ)) (table v)
  rw [quadratic_mix]
  have full : 1≤quadratic (fun i => (c i:ℝ)) (fun i j => (gram i j:ℝ)) := IsingFanoCharges.all_odd c odd
  linarith only [mul_le_mul_of_nonneg_left full lo,mul_le_mul_of_nonneg_left one (sub_nonneg.mpr hi)]

end PhysicalPnp.IsingFanoVisibility
