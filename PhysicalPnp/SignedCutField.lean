import PhysicalPnp.SignedCutCoarea

/-! Continuous signed total variation on a bounded interval has an attained
minimum determined by the binary cut optimum. Rational records give a
finite threshold decoder and a perturbation bound. -/

namespace PhysicalPnp.SignedCutField

open SignedCut (Network weight polarity)
open SignedCutCoarea (variation bitField threshold steps)

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def InBand (r : K) (u : V→K) := ∀ i, 0≤u i ∧ u i≤r

theorem scaled [Fintype E] (G : Network V E) (x : V→Bool) {r : K} (pos : 0≤r) (u : V→K) :
    variation G x (fun i => r*u i)=r*variation G x u := by
  simp only [variation,← mul_sub,abs_mul,abs_of_nonneg pos,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem binary_lower [Fintype V] [Fintype E] (G : Network V E) (x : V→Bool) (z : ℤ)
    (minimum : ∀ S,z≤weight G x S) {r : K} (positive : 0<r) (u : V→K) (band : InBand r u) :
    r*(z:K)≤variation G x u := by
  let unit := fun i => u i/r
  have lo (i) : 0≤unit i := div_nonneg (band i).1 positive.le
  have hi (i) : unit i≤1 := (div_le_one positive).mpr (band i).2
  have value : (z:K)≤variation G x unit := by
    by_contra! low
    obtain ⟨t,_,bad⟩ := SignedCutCoarea.threshold_below G x unit lo hi low
    exact (not_lt_of_ge (by exact_mod_cast minimum (threshold unit t))) bad
  have same : (fun i => r*unit i)=u := by
    funext i; dsimp [unit]; field_simp
  rw [← same,scaled G x positive.le unit]
  exact mul_le_mul_of_nonneg_left value positive.le

def extremal (r : K) (S : V→Bool) (i : V) := r*bitField S i

omit [IsStrictOrderedRing K] in
theorem extremal_in_band {r : K} (positive : 0≤r) (S : V→Bool) : InBand r (extremal r S) := by
  intro i
  cases h : S i <;> simp [extremal,bitField,h,positive]

theorem extremal_value [Fintype E] (G : Network V E) (x S : V→Bool) {r : K} (positive : 0≤r) :
    variation G x (extremal r S)=r*(weight G x S:K) := by
  change variation G x (fun i => r*bitField S i)=_
  rw [scaled G x positive,SignedCutCoarea.variation_bit]

theorem minimum [Fintype V] [Fintype E] (G : Network V E) (x : V→Bool) (z : ℤ)
    (low : ∀ S,z≤weight G x S) (hit : ∃ S,weight G x S=z) {r : K} (positive : 0<r) :
    (∀ u,InBand r u → r*(z:K)≤variation G x u) ∧
    ∃ u,InBand r u ∧ variation G x u=r*(z:K) := by
  obtain ⟨S,e⟩ := hit
  exact ⟨binary_lower G x z low positive,extremal r S,extremal_in_band positive.le S,
    (extremal_value G x S positive.le).trans (by rw [e])⟩

/-- Uniform errors in readings from all sites can shift the signed total
variation by at most two errors per unit interaction. -/
theorem stable [Fintype E] (G : Network V E) (x : V→Bool) (u v : V→K) (ε : K)
    (noise : ∀ i,|v i-u i|≤ε) :
    |variation G x v-variation G x u|≤2*(Fintype.card E:K)*ε := by
  have term (e : E) : |(polarity G x e:K)*(|v (G.left e)-v (G.right e)|-|u (G.left e)-u (G.right e)|)|≤ε+ε := by
    have sign : |(polarity G x e:K)|=1 := by unfold polarity; split <;> norm_num
    rw [abs_mul,sign,one_mul]
    apply (abs_abs_sub_abs_le_abs_sub _ _).trans
    rw [show v (G.left e)-v (G.right e)-(u (G.left e)-u (G.right e))=
      (v (G.left e)-u (G.left e))-(v (G.right e)-u (G.right e)) by ring]
    exact (abs_sub _ _).trans (add_le_add (noise _) (noise _))
  rw [variation,variation,← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun e _ => term e)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at bound
  exact bound.trans_eq (by ring)

section Rational

variable [Fintype V] [Fintype E]

/-- Stop at the first strictly improving threshold of the measured record. -/
def scan (G : Network V E) (x : V→Bool) (u : V→ℚ) :=
  (steps u).find? fun t => decide (weight G x (threshold u t)<0)

theorem scan_sound (G : Network V E) (x : V→Bool) (u : V→ℚ) {t : ℚ}
    (hit : scan G x u=some t) : weight G x (threshold u t)<0 :=
  of_decide_eq_true (List.find?_some (p:=fun s => decide (weight G x (threshold u s)<0)) hit)

theorem scan_complete (G : Network V E) (x : V→Bool) (u : V→ℚ) (band : InBand 1 u)
    (low : variation G x u<0) : ∃ t,scan G x u=some t := by
  obtain ⟨t,ht,neg⟩ := SignedCutCoarea.threshold_below G x u (fun i => (band i).1) (fun i => (band i).2) low
  have bad : weight G x (threshold u t)<0 := by exact_mod_cast neg
  cases h : scan G x u with
  | some v => exact ⟨v,rfl⟩
  | none =>
    have none := List.find?_eq_none.mp h t ht
    simp [bad] at none

theorem robust_scan (G : Network V E) (x : V→Bool) (u v : V→ℚ) (band : InBand 1 v) (ε : ℚ)
    (noise : ∀ i,|v i-u i|≤ε) (margin : variation G x u+2*(Fintype.card E:ℚ)*ε<0) :
    ∃ t,scan G x v=some t ∧ weight G x (threshold v t)<0 := by
  obtain ⟨t,h⟩ := scan_complete G x v band (by linarith only [(abs_le.mp (stable G x u v ε noise)).2,margin])
  exact ⟨t,h,scan_sound G x _ h⟩

theorem checked_scan (G : Network V E) (x : V→Bool) (u : V→ℚ) (check : (V→Bool)→Option A)
    (accept : ∀ S,weight G x S<0 → (check S).isSome=true) (band : InBand 1 u) (low : variation G x u<0) :
    ∃ a, (scan G x u).bind (fun t => check (threshold u t))=some a := by
  obtain ⟨t,hit⟩ := scan_complete G x u band low
  rw [hit]
  exact Option.isSome_iff_exists.mp (accept _ (scan_sound G x u hit))

end Rational

/-- A full analog record less than half a unit from a binary field decodes
the identical mask by a single threshold, regardless of the graph size. -/
theorem threshold_half {V : Type*} (S : V→Bool) (u : V→ℚ)
    (close : ∀ i, |u i-bitField S i|<1/2) : threshold u (1/2) = S := by
  funext i
  have h := abs_lt.mp (close i)
  cases bit : S i with
  | false =>
    have upper : u i<1/2 := by simpa [bitField,bit] using h.2
    exact decide_eq_false (not_le.mpr upper)
  | true =>
    have lower : -(1/2:ℚ)<u i-1 := by simpa [bitField,bit] using h.1
    exact decide_eq_true (show (1/2:ℚ)≤u i by linarith)

end PhysicalPnp.SignedCutField
