import PhysicalPnp.WarmGaugeCyclesBounds

/-! A positive term occurs for every even set of cables of the ferromagnetic patch
network. Expand the ferromagnetic bonds inside each square into positive sums of
equality constraints. Each constrained character sum is nonnegative, and the
term imposing every internal equality is strictly positive. -/
namespace PhysicalPnp.WarmGaugeCycles

open IsingPatchNetwork (width Cable Patches terminal)
open WarmPatchElimination (z baseWeight normalizer)
set_option synthInstance.maxSize 2048

private abbrev Inside (N : ℕ) := Fin N × Bool × Fin (width N+1) × Fin (width N)
private def readInside (a : Patches N) (e : Inside N) (endBit : Bool) :=
  let j := if endBit then e.2.2.2.succ else e.2.2.2.castSucc
  if e.2.1 then a e.1 e.2.2.1 j else a e.1 j e.2.2.1

private def obeys (T : Finset (Inside N)) (a : Patches N) :=
  ∀ e ∈ T, readInside a e false=readInside a e true
private instance (T : Finset (Inside N)) (a : Patches N) : Decidable (obeys T a) :=
  inferInstanceAs (Decidable (∀e∈T,_))

private def character (S : Finset (Cable N)) (a : Patches N) := ∏e∈S,edgeSign (fun _=>false) a e

private def constrained (T : Finset (Inside N)) (S : Finset (Cable N)) : ℚ :=
  ∑a, if obeys T a then character S a else 0

private def scale (N : ℕ) := z^(Fintype.card (Inside N)) * ∏ e : Cable N,normalizer e

private theorem base_expansion (a : Patches N) :
    baseWeight a=scale N*∑T : Finset (Inside N),if obeys T a then (1/3:ℚ)^T.card else 0 := by
  let good (e : Inside N) : ℚ := if readInside a e false=readInside a e true then 1/3 else 0
  have energy : (∑i,IsingConsensus.energy (a i)) =
      ∑e : Inside N, HotChain.mismatch (readInside a e false) (readInside a e true) := by
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,IsingConsensus.energy,IsingConsensus.line,
      readInside,Bool.false_eq_true,if_false,if_true]
  have edge (u v : Bool) : z^HotChain.mismatch u v=z*(1+if u=v then (1/3:ℚ) else 0) := by
    cases u <;> cases v <;> norm_num [z,HotChain.mismatch]
  have power (T : Finset (Inside N)) : (∏e∈T,good e)=(if obeys T a then (1/3:ℚ)^T.card else 0) := by
    by_cases h : obeys T a
    · rw [if_pos h,←Finset.prod_const]
      exact Finset.prod_congr rfl (fun e mem=>if_pos (h e mem))
    · rw [if_neg h]
      change ¬∀e∈T,_ at h
      push_neg at h
      obtain ⟨e,mem,bad⟩:=h
      exact Finset.prod_eq_zero mem (if_neg bad)
  unfold baseWeight WarmPatchElimination.patchWeight scale
  rw [energy,←Finset.prod_pow_eq_pow_sum]
  simp only [edge]
  change (∏e : Inside N, z*(1+good e)) * _=_
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Finset.prod_one_add,
    Finset.powerset_univ]
  simp_rw [power]
  ring

private theorem coefficient_expansion (S : Finset (Cable N)) :
    coefficient (fun _=>false) S = scale N*∑T : Finset (Inside N),(1/3:ℚ)^T.card*constrained T S := by
  change (∑a : Patches N,baseWeight a*character S a)=_
  simp_rw [base_expansion]
  simp only [mul_assoc,←Finset.mul_sum]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  simp only [constrained,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a _=>by by_cases h : obeys T a <;> simp [h])

private def translate (b : Patches N) : Patches N ≃ Patches N where
  toFun a i r c := b i r c ^^ a i r c
  invFun a i r c := b i r c ^^ a i r c
  left_inv a := by funext i r c; simp
  right_inv a := by funext i r c; simp

private theorem sign_xor (a b : Bool) : spinSign (a ^^ b)=spinSign a*spinSign b := by
  cases a <;> cases b <;> norm_num [spinSign]

private theorem character_translate (S : Finset (Cable N)) (a b : Patches N) :
    character S (translate b a)=character S b*character S a := by
  rw [character,character,character,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  simp [edgeSign,terminal,translate,sign_xor,show spinSign false=1 by rfl]
  ring

private theorem obeys_translate (T : Finset (Inside N)) (a b : Patches N) (hb : obeys T b) :
    obeys T (translate b a) ↔ obeys T a := by
  have val (e : Inside N) (s : Bool) :
      readInside (translate b a) e s=(readInside b e s ^^ readInside a e s) := by
    cases h : e.2.1 <;> simp [readInside,translate,h]
  simp only [obeys,val]
  exact forall_congr' (fun e=>forall_congr' (fun he=>by rw [hb e he,Bool.xor_right_inj]))

private theorem character_cases (S : Finset (Cable N)) (a : Patches N) :
    character S a=1 ∨ character S a= -1 := by
  apply (abs_eq (by norm_num : (0:ℚ)≤1)).mp
  simp [character,Finset.abs_prod,abs_edgeSign]

private theorem constrained_nonneg (T : Finset (Inside N)) (S : Finset (Cable N)) :
    0≤constrained T S := by
  by_cases h : ∃b,obeys T b ∧ character S b= -1
  · obtain ⟨b,hb,minus⟩ := h
    have perm := (translate b).sum_comp (fun a=>if obeys T a then character S a else 0)
    change (∑a : Patches N,if obeys T (translate b a) then character S (translate b a) else 0)=constrained T S at perm
    have opposite (a : Patches N) : (if obeys T a then -character S a else 0) =
        -(if obeys T a then character S a else 0) := by split <;> simp
    simp_rw [obeys_translate T _ b hb,character_translate,minus,neg_one_mul,opposite,Finset.sum_neg_distrib] at perm
    change -constrained T S=constrained T S at perm
    linarith
  · apply Finset.sum_nonneg
    intro a _
    split_ifs with obey
    · rw [(character_cases S a).resolve_right (fun n=>h ⟨a,obey,n⟩)]
      norm_num
    · rfl

private theorem flat_if_all (a : Patches N) (all : obeys Finset.univ a) (p : Fin N)
    (r c : Fin (width N+1)) : a p r c=a p 0 0 := by
  have hor (j : Fin (width N)) : a p r j.castSucc=a p r j.succ :=
    all (p,true,r,j) (Finset.mem_univ _)
  have ver (j : Fin (width N)) : a p j.castSucc 0=a p j.succ 0 :=
    all (p,false,0,j) (Finset.mem_univ _)
  have row : a p r c=a p r 0 := by
    induction c using Fin.induction with
    | zero => rfl
    | succ j ih => exact (hor j).symm.trans ih
  have column (v : Fin (width N+1)) : a p v 0=a p 0 0 := by
    induction v using Fin.induction with
    | zero => rfl
    | succ j ih => exact (ver j).symm.trans ih
  exact row.trans (column r)

private theorem flat_character (S : Finset (Cable N)) (even : ∀i,Even (incidence i S))
    (a : Patches N) (all : obeys Finset.univ a) : character S a=1 := by
  let sign (i : Fin N) := spinSign (a i 0 0)
  have endpoints (e : Cable N) : edgeSign (fun _=>false) a e=
      ∏i : Fin N,if touches i e then sign i else 1 := by
    have split (i : Fin N) : (if touches i e then sign i else 1) =
        (if e.1.val.1=i then sign i else 1)*(if e.1.val.2=i then sign i else 1) := by
      by_cases l : e.1.val.1=i
      · have r : e.1.val.2≠i := fun h=>e.1.property.ne (l.trans h.symm)
        simp [touches,l,r]
      · by_cases r : e.1.val.2=i <;> simp [touches,l,r]
    simp only [split,Finset.prod_mul_distrib,Finset.prod_ite_eq,Finset.mem_univ,if_true]
    simp only [edgeSign,terminal,Bool.false_eq_true,if_false,if_true,flat_if_all a all,
      show spinSign false=1 by rfl,one_mul,sign]
  have even_power (i : Fin N) : sign i^incidence i S=1 := by
    cases h : a i 0 0 <;> simp [sign,spinSign,h,(even i).neg_one_pow]
  simp only [character,endpoints]
  rw [Finset.prod_comm]
  apply Finset.prod_eq_one
  intro i _
  rw [Finset.prod_ite]
  simpa [incidence] using even_power i

private theorem constrained_all_pos (S : Finset (Cable N)) (even : ∀i,Even (incidence i S)) :
    0<constrained Finset.univ S := by
  apply Finset.sum_pos'
  · intro a _
    split_ifs with h
    · rw [flat_character S even a h]
      norm_num
    · rfl
  · let a : Patches N := fun _ _ _=>false
    have yes : obeys Finset.univ a := by simp [obeys,readInside,a]
    refine ⟨a,Finset.mem_univ _,?_⟩
    rw [if_pos yes,flat_character S even a yes]
    norm_num

theorem positive_even (S : Finset (Cable N)) (even : ∀i,Even (incidence i S)) :
    0<coefficient (fun _=>false) S := by
  rw [coefficient_expansion]
  apply mul_pos
  · exact mul_pos (pow_pos (by norm_num [z]) _) (Finset.prod_pos (fun e _=>WarmPatchElimination.normalizer_pos e))
  · exact Finset.sum_pos' (fun T _=>mul_nonneg (by positivity) (constrained_nonneg T S))
      ⟨Finset.univ,Finset.mem_univ _,mul_pos (by positivity) (constrained_all_pos S even)⟩

/-- Exact support of the warm expansion for the ferromagnetic signing. -/
theorem positive_iff (S : Finset (Cable N)) :
    0<coefficient (fun _=>false) S ↔ ∀i,Even (incidence i S) := by
  refine ⟨fun positive i=>?_,positive_even S⟩
  by_contra uneven
  rw [odd_zero (fun _=>false) S i (Nat.not_even_iff_odd.mp uneven)] at positive
  exact (lt_irrefl _ positive)

end PhysicalPnp.WarmGaugeCycles
