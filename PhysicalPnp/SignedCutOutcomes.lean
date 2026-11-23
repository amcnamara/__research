import PhysicalPnp.IsingDirectionalStability

/-! Total variation of the full outcome distributions of one common
measurement. A negative signed score yields a verifier witness using one
outcome and one scalar threshold. -/

namespace PhysicalPnp.SignedCutOutcomes

open SignedCut (Network polarity weight)
open SignedCutCoarea (variation)
open SignedCutField (InBand)

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

structure Table (V A K : Type*) [Fintype A] [Field K] [LinearOrder K] where
  prob : V→A→K
  nonnegative : ∀ i a,0≤prob i a
  mass : ∀ i,∑ a,prob i a=1

theorem band [Fintype A] (p : Table V A K) (a : A) : InBand 1 (fun i => p.prob i a) := by
  intro i
  exact ⟨p.nonnegative i a,(Finset.single_le_sum (fun b _ => p.nonnegative i b) (Finset.mem_univ a)).trans_eq (p.mass i)⟩

def tv [Fintype A] (p q : A→K) := (∑ a,|p a-q a|)/2
def score [Fintype A] [Fintype E] (G : Network V E) (x : V→Bool) (p : Table V A K) :=
  ∑ e,(polarity G x e:K)*tv (p.prob (G.left e)) (p.prob (G.right e))

omit [IsStrictOrderedRing K] in
theorem sum_outcomes [Fintype A] [Fintype E] (G : Network V E) (x : V→Bool) (p : Table V A K) :
    score G x p=(∑ a,variation G x (fun i => p.prob i a))/2 := by
  unfold score tv variation
  simp_rw [← mul_div_assoc,Finset.mul_sum]
  rw [← Finset.sum_div,Finset.sum_comm]

theorem adverse [Fintype A] [Fintype E] (G : Network V E) (x : V→Bool) (p : Table V A K)
    (low : score G x p<0) : ∃ a,variation G x (fun i => p.prob i a)<0 := by
  by_contra! allSafe
  rw [sum_outcomes] at low
  exact (not_lt_of_ge (div_nonneg (Finset.sum_nonneg (fun a _ => allSafe a)) (by norm_num))) low

def binary (S : V→Bool) : Table V Bool K where
  prob i a := if S i=a then 1 else 0
  nonnegative i a := by split <;> simp
  mass i := by rw [Fintype.sum_bool]; cases h : S i <;> simp

theorem binary_score [Fintype E] (G : Network V E) (x S : V→Bool) :
    score G x (binary S : Table V Bool K)=(weight G x S:K) := by
  unfold score weight
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro e _
  cases a : S (G.left e) <;> cases b : S (G.right e) <;>
    norm_num [tv,Fintype.sum_bool,binary,a,b,SignedCut.crosses]

theorem witness_iff [Fintype V] [Fintype E] (G : Network V E) (x : V→Bool) :
    (∃ p : Table V Bool K,score G x p<0) ↔ ∃ S,weight G x S<0 := by
  constructor
  · rintro ⟨p,low⟩
    obtain ⟨a,negative⟩ := adverse G x p low
    obtain ⟨t,_,cut⟩ := SignedCutCoarea.threshold_below G x _ (fun i => (band p a i).1) (fun i => (band p a i).2) negative
    exact ⟨_,by exact_mod_cast cut⟩
  · rintro ⟨S,bad⟩
    exact ⟨binary S,by rw [binary_score]; exact_mod_cast bad⟩

theorem tv_triangle [Fintype A] (p q r : A→K) : tv p r≤tv p q+tv q r := by
  unfold tv
  rw [← add_div,← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => abs_sub_le _ _ _)) (by norm_num)

omit [IsStrictOrderedRing K] in
theorem tv_comm [Fintype A] (p q : A→K) : tv p q=tv q p := by simp only [tv,abs_sub_comm]

theorem noise [Fintype A] [Fintype E] (G : Network V E) (x : V→Bool) (p q : Table V A K)
    (ε : K) (close : ∀ i,tv (p.prob i) (q.prob i)≤ε) :
    |score G x q-score G x p|≤2*(Fintype.card E:K)*ε := by
  have dist (i j) : tv (q.prob i) (q.prob j)≤tv (p.prob i) (p.prob j)+(ε+ε) := by
    have h := tv_triangle (q.prob i) (p.prob i) (q.prob j)
    rw [tv_comm (q.prob i) (p.prob i)] at h
    linarith only [h,tv_triangle (p.prob i) (p.prob j) (q.prob j),close i,close j]
  have back (i j) : tv (p.prob i) (p.prob j)≤tv (q.prob i) (q.prob j)+(ε+ε) := by
    have h := tv_triangle (q.prob i) (q.prob j) (p.prob j)
    rw [tv_comm (q.prob j) (p.prob j)] at h
    linarith only [h,tv_triangle (p.prob i) (q.prob i) (p.prob j),close i,close j]
  unfold score
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have edge (e : E) : |(polarity G x e:K)*tv (q.prob (G.left e)) (q.prob (G.right e))-
      (polarity G x e:K)*tv (p.prob (G.left e)) (p.prob (G.right e))|≤ε+ε := by
    have unit : |(polarity G x e:K)|=1 := by unfold polarity; split <;> norm_num
    rw [← mul_sub,abs_mul,unit,one_mul]
    exact abs_le.mpr ⟨by linarith only [back (G.left e) (G.right e)],by linarith only [dist (G.left e) (G.right e)]⟩
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun e _ => edge e)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  exact h.trans_eq (by ring)

def read [Fintype E] (G : Network V E) (x : V→Bool) (p : Table V (Fin n) ℚ) :=
  (List.finRange n).find? (fun a => decide (variation G x (fun i => p.prob i a)<0))

theorem checked [Fintype E] (G : Network V E) (x : V→Bool) (p : Table V (Fin n) ℚ)
    (check : Fin n→Option B) (accept : ∀ a,variation G x (fun i => p.prob i a)<0 → ∃ b,check a=some b)
    (low : score G x p<0) : ∃ b,(read G x p).bind check=some b := by
  obtain ⟨a,good⟩ := adverse G x p low
  cases h : read G x p with
  | none => exact False.elim (by simpa [good] using List.find?_eq_none.mp h a (List.mem_finRange a))
  | some j =>
    exact accept j (of_decide_eq_true (List.find?_some (p:=fun k => decide (variation G x (fun i => p.prob i k)<0)) h))

def decode (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t)
    (p : Table (IsingPatchLayout.Spin (IsingTwoTrackVerifier.order (ParsimoniousCNF.verifierCNF V x w t))) (Fin n) ℚ) :
    Option (Thermal.AcceptingCertificates V x w t) :=
  let F := ParsimoniousCNF.verifierCNF V x w t
  (read (IsingImprovement.graph F) (IsingImprovement.reference F) p).bind fun a =>
    IsingDirectionalStability.decode V x w t total (fun i => p.prob i a)

theorem decode_verifier (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t)
    (p : Table (IsingPatchLayout.Spin (IsingTwoTrackVerifier.order (ParsimoniousCNF.verifierCNF V x w t))) (Fin n) ℚ)
    (low : let F := ParsimoniousCNF.verifierCNF V x w t
      score (IsingImprovement.graph F) (IsingImprovement.reference F) p<0) :
    ∃ c,decode V x w t total p=some c := by
  let F := ParsimoniousCNF.verifierCNF V x w t
  exact checked (IsingImprovement.graph F) (IsingImprovement.reference F) p
    (fun a => IsingDirectionalStability.decode V x w t total (fun i => p.prob i a))
    (fun a => IsingDirectionalStability.decode_negative V x w t total _ (band p a)) low

theorem decode_noisy (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t)
    (p q : Table (IsingPatchLayout.Spin (IsingTwoTrackVerifier.order (ParsimoniousCNF.verifierCNF V x w t))) (Fin n) ℚ)
    (ε : ℚ) (close : ∀ i,tv (p.prob i) (q.prob i)≤ε)
    (margin : let F := ParsimoniousCNF.verifierCNF V x w t
      score (IsingImprovement.graph F) (IsingImprovement.reference F) p+
        2*(Fintype.card (IsingPatchLayout.Bond (IsingTwoTrackVerifier.order F)):ℚ)*ε<0) :
    ∃ c,decode V x w t total q=some c := by
  let F := ParsimoniousCNF.verifierCNF V x w t
  apply decode_verifier V x w t total q
  have error := (abs_le.mp (noise (IsingImprovement.graph F) (IsingImprovement.reference F) p q ε close)).2
  dsimp only at margin ⊢
  change score (IsingImprovement.graph F) (IsingImprovement.reference F) q<0
  change score (IsingImprovement.graph F) (IsingImprovement.reference F) p+
    2*(Fintype.card (IsingPatchLayout.Bond (IsingTwoTrackVerifier.order F)):ℚ)*ε<0 at margin
  linarith only [margin,error]

end PhysicalPnp.SignedCutOutcomes
