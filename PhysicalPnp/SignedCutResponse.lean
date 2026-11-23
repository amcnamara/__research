import PhysicalPnp.SignedCutConvex

/-! The same three-spin experiment distinguishes the linear response from
every other normalized convex bond law on [0,1]. A stable spin triangle
has a falsely negative reading for all of those other laws. -/

namespace PhysicalPnp.SignedCutResponse

open SignedCut (Network polarity weight)
open SignedCutField (InBand)

noncomputable def response [Fintype E] (law : ℝ→ℝ) (G : Network V E) (x : V→Bool) (u : V→ℝ) :=
  ∑ e,(polarity G x e:ℝ)*law |u (G.left e)-u (G.right e)|

def Sound (law : ℝ→ℝ) := ∀ (V E : Type) [Fintype V] [Fintype E] (G : Network V E)
  (x : V→Bool), (∀ S,0≤weight G x S) → ∀ u,InBand 1 u → 0≤response law G x u

def triangle : Network (Fin 3) (Fin 3) :=
  ⟨![0,1,0],![1,2,2],![false,false,true]⟩

def flat (_ : Fin 3) := false
noncomputable def probe : Fin 3→ℝ := ![0,1/2,1]

theorem triangle_stable : ∀ S,0≤weight triangle flat S := by decide

theorem probe_band : InBand 1 probe := by
  intro i
  fin_cases i <;> norm_num [probe,Matrix.cons_val]

theorem probe_score (law : ℝ→ℝ) : response law triangle flat probe = 2*law (1/2)-law 1 := by
  simp [response,triangle,flat,probe,Fin.sum_univ_three,polarity,SignedCut.cost,
    IsingSignedPatch.edgeCost,HotChain.mismatch,Matrix.cons_val,abs_of_nonneg]
  norm_num [abs_of_nonneg (show (0:ℝ)≤1/2 by norm_num)]
  ring

private theorem chord (law : ℝ→ℝ) (conv : ConvexOn ℝ (Set.Icc 0 1) law)
    (start : law 0=0) (finish : law 1=1) {t : ℝ} (ht : t∈Set.Icc 0 1) : law t≤t := by
  have h := conv.2 (show (0:ℝ)∈Set.Icc 0 1 by constructor <;> norm_num)
    (show (1:ℝ)∈Set.Icc 0 1 by constructor <;> norm_num) (sub_nonneg.mpr ht.2) ht.1
    (show 1-t+t=1 by ring)
  simpa [smul_eq_mul,start,finish] using h

/-- A single calibration bounds the error of the proposed response over
the entire interval. The quantity on the right is the spurious gain in
the three-spin probe. -/
theorem calibration (law : ℝ→ℝ) (conv : ConvexOn ℝ (Set.Icc 0 1) law)
    (start : law 0=0) (finish : law 1=1) {t : ℝ} (ht : t∈Set.Icc 0 1) :
    0≤t-law t ∧ t-law t≤ -response law triangle flat probe := by
  have other : 1-t∈Set.Icc 0 1 := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have pair := conv.2 ht other (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num)
    (show (1/2:ℝ)+1/2=1 by norm_num)
  simp only [smul_eq_mul,show (1/2:ℝ)*t+1/2*(1-t)=1/2 by ring] at pair
  rw [probe_score,finish]
  exact ⟨sub_nonneg.mpr (chord law conv start finish ht),by linarith only [chord law conv start finish other,pair]⟩

theorem sound_of_linear (law : ℝ→ℝ) (linear : ∀ t∈Set.Icc (0:ℝ) 1,law t=t) : Sound law := by
  intro V E _ _ G x stable u band
  have equal : response law G x u=SignedCutCoarea.variation G x u := by
    apply Finset.sum_congr rfl
    intro e _
    have bound : |u (G.left e)-u (G.right e)|≤1 := by
      obtain ⟨il,iu⟩ := band (G.left e)
      obtain ⟨jl,ju⟩ := band (G.right e)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    rw [linear _ ⟨abs_nonneg _,bound⟩]
  rw [equal]
  simpa only [Int.cast_zero,mul_zero] using SignedCutField.binary_lower G x 0 stable zero_lt_one u band

theorem probe_iff_linear (law : ℝ→ℝ) (conv : ConvexOn ℝ (Set.Icc 0 1) law)
    (start : law 0=0) (finish : law 1=1) :
    0≤response law triangle flat probe ↔ ∀ t∈Set.Icc (0:ℝ) 1,law t=t := by
  constructor
  · intro safe t ht
    obtain ⟨lo,hi⟩ := calibration law conv start finish ht
    linarith
  · intro linear
    exact sound_of_linear law linear _ _ triangle flat triangle_stable probe probe_band

theorem convex_law_sound_iff (law : ℝ→ℝ) (conv : ConvexOn ℝ (Set.Icc 0 1) law)
    (start : law 0=0) (finish : law 1=1) :
    Sound law ↔ ∀ t∈Set.Icc (0:ℝ) 1,law t=t :=
  ⟨fun sound => (probe_iff_linear law conv start finish).mp
    (sound _ _ triangle flat triangle_stable probe probe_band), sound_of_linear law⟩

end PhysicalPnp.SignedCutResponse
