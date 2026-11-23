import PhysicalPnp.SignedCutConcaveLaw
import PhysicalPnp.SignedCutClip
import PhysicalPnp.IsingDirectionalStability

/-! A nondecreasing concave response can be decoded without evaluating
the response law. Only the recorded site levels and the known wiring are
used in the finite scan. -/

namespace PhysicalPnp.SignedCutConcaveResponse

open SignedCut (Network polarity weight)
open SignedCutField (InBand)

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def gap (G : Network V E) (u : V→K) (e : E) := |u (G.left e)-u (G.right e)|
def samples [Fintype E] (G : Network V E) (u : V→K) := Finset.univ.image (gap G u)
def score [Fintype E] (G : Network V E) (x : V→Bool) (f : K→K) (u : V→K) :=
  ∑ e,(polarity G x e:K)*f (gap G u e)

theorem domain [Fintype E] (G : Network V E) (u : V→K) (band : InBand 1 u) :
    ∀ t∈samples G u,t∈Set.Icc 0 1 := by
  intro t ht
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨a,b⟩ := band (G.left e)
  obtain ⟨c,d⟩ := band (G.right e)
  exact ⟨abs_nonneg _,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem window_of_negative [Fintype V] [Fintype E] (G : Network V E) (x : V→Bool) (f : K→K)
    (zero : f 0=0) (mono : MonotoneOn f (Set.Icc 0 1)) (concave : ConcaveOn K (Set.Icc 0 1) f)
    (u : V→K) (band : InBand 1 u) (low : score G x f u<0) :
    ∃ s∈samples G u,∃ t∈SignedCutClip.levels u s,weight G x (SignedCutClip.mask u s t)<0 := by
  obtain ⟨L,_,valid,agrees⟩ := SignedCutConcaveLaw.interpolate f (samples G u) (domain G u band) zero mono concave
  have same : score G x f u=(L.map (fun p => p.2*SignedCutClip.response G x u p.1)).sum := by
    rw [← SignedCutClip.mixture_expand]
    apply Finset.sum_congr rfl
    intro e _
    rw [← agrees _ (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩)]
    rfl
  by_contra! none
  have nonnegative : 0≤(L.map (fun p => p.2*SignedCutClip.response G x u p.1)).sum := by
    apply List.sum_nonneg
    intro v hv
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
    apply mul_nonneg (valid p hp).2.2
    by_contra! drop
    obtain ⟨t,ht,bad⟩ := SignedCutClip.negative_window G x u (valid p hp).2.1.le drop
    exact (not_lt_of_ge (none p.1 (valid p hp).1 t ht)) bad
  exact (not_lt_of_ge nonnegative) (same ▸ low)

theorem safe [Fintype V] [Fintype E] (G : Network V E) (x : V→Bool) (f : K→K)
    (zero : f 0=0) (mono : MonotoneOn f (Set.Icc 0 1)) (concave : ConcaveOn K (Set.Icc 0 1) f)
    (stable : ∀ S,0≤weight G x S) (u : V→K) (band : InBand 1 u) : 0≤score G x f u := by
  by_contra! negative
  obtain ⟨s,_,t,_,low⟩ := window_of_negative G x f zero mono concave u band negative
  exact (not_lt_of_ge (stable _)) low

theorem binary [Fintype E] (G : Network V E) (x S : V→Bool) (f : K→K) (zero : f 0=0) :
    score G x f (SignedCutCoarea.bitField S)=f 1*(weight G x S:K) := by
  simp only [score,weight,Int.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  cases a : S (G.left e) <;> cases b : S (G.right e) <;>
    simp [gap,SignedCut.crosses,SignedCutCoarea.bitField,a,b,zero,mul_comm]

theorem downhill_iff [Fintype V] [Fintype E] (G : Network V E) (x : V→Bool) (f : K→K)
    (zero : f 0=0) (positive : 0<f 1) (mono : MonotoneOn f (Set.Icc 0 1)) (concave : ConcaveOn K (Set.Icc 0 1) f) :
    (∃ u,InBand 1 u ∧ score G x f u<0) ↔ ∃ S,weight G x S<0 := by
  constructor
  · rintro ⟨u,band,low⟩
    obtain ⟨s,_,t,_,bad⟩ := window_of_negative G x f zero mono concave u band low
    exact ⟨_,bad⟩
  · rintro ⟨S,negative⟩
    refine ⟨SignedCutCoarea.bitField S,fun i => ?_,?_⟩
    · cases b : S i <;> simp [SignedCutCoarea.bitField,b]
    · rw [binary G x S f zero]
      exact mul_neg_of_pos_of_neg positive (by exact_mod_cast negative)

def windows [Fintype V] [Fintype E] (G : Network V E) (u : V→K) :=
  ((samples G u).sort (·≤·)).flatMap (fun s => (SignedCutClip.levels u s).map (fun t => (s,t)))

omit [IsStrictOrderedRing K] in
theorem windows_bound [Fintype V] [Fintype E] (G : Network V E) (u : V→K) :
    (windows G u).length≤2*Fintype.card V*Fintype.card E := by
  have aux (l : List K) : (l.flatMap (fun s => (SignedCutClip.levels u s).map (fun t => (s,t)))).length≤2*Fintype.card V*l.length := by
    induction l with
    | nil => simp
    | cons s l ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.mul_succ]
      have bound := SignedCutClip.level_bound u s
      omega
  have num : (samples G u).card≤Fintype.card E := Finset.card_image_le.trans (by simp)
  exact (aux _).trans (Nat.mul_le_mul_left _ ((Finset.length_sort ..).le.trans num))

/-- The search uses the same loops for every response law. -/
def scan [Fintype V] [Fintype E] (G : Network V E) (x : V→Bool) (u : V→ℚ) :=
  (windows G u).find? (fun p => decide (weight G x (SignedCutClip.mask u p.1 p.2)<0))

theorem scan_checked [Fintype V] [Fintype E] (G : Network V E) (x : V→Bool) (u : V→ℚ)
    (check : (V→Bool)→Option A) (accept : ∀ S,weight G x S<0 → (check S).isSome=true)
    (f : ℚ→ℚ) (zero : f 0=0) (mono : MonotoneOn f (Set.Icc 0 1)) (concave : ConcaveOn ℚ (Set.Icc 0 1) f)
    (band : InBand 1 u) (low : score G x f u<0) :
    ∃ a,(scan G x u).bind (fun p => check (SignedCutClip.mask u p.1 p.2))=some a := by
  obtain ⟨s,hs,t,ht,negative⟩ := window_of_negative G x f zero mono concave u band low
  have mem : (s,t)∈windows G u := List.mem_flatMap.mpr ⟨s,(Finset.mem_sort _).mpr hs,List.mem_map.mpr ⟨t,ht,rfl⟩⟩
  cases h : scan G x u with
  | none => exact False.elim (by simpa [negative] using List.find?_eq_none.mp h (s,t) mem)
  | some p =>
    have cut : weight G x (SignedCutClip.mask u p.1 p.2)<0 :=
      of_decide_eq_true (List.find?_some (p:=fun z : ℚ × ℚ => decide (weight G x (SignedCutClip.mask u z.1 z.2)<0)) h)
    exact Option.isSome_iff_exists.mp (accept _ cut)

def decode (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t)
    (u : IsingPatchLayout.Spin (IsingTwoTrackVerifier.order (ParsimoniousCNF.verifierCNF V x w t))→ℚ) :
    Option (Thermal.AcceptingCertificates V x w t) :=
  let F := ParsimoniousCNF.verifierCNF V x w t
  (scan (IsingImprovement.graph F) (IsingImprovement.reference F) u).bind fun p =>
    IsingImprovement.tryCertificate V x w t total (SignedCutClip.mask u p.1 p.2)

theorem decode_verifier (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t)
    (u : IsingPatchLayout.Spin (IsingTwoTrackVerifier.order (ParsimoniousCNF.verifierCNF V x w t))→ℚ)
    (f : ℚ→ℚ) (zero : f 0=0) (mono : MonotoneOn f (Set.Icc 0 1)) (concave : ConcaveOn ℚ (Set.Icc 0 1) f)
    (band : InBand 1 u) (low : let F := ParsimoniousCNF.verifierCNF V x w t
      score (IsingImprovement.graph F) (IsingImprovement.reference F) f u<0) :
    ∃ c,decode V x w t total u=some c := by
  let F := ParsimoniousCNF.verifierCNF V x w t
  exact scan_checked (IsingImprovement.graph F) (IsingImprovement.reference F) u (IsingImprovement.tryCertificate V x w t total)
    (fun S => (IsingImprovement.tryCertificate_iff V x w t total S).mpr) f zero mono concave band low

def Downhill (F : LocalReferenceSpin.Formula d) (f : ℚ→ℚ) :=
  ∃ u,InBand 1 u ∧ score (IsingImprovement.graph F) (IsingImprovement.reference F) f u<0

theorem word_iff (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t)
    (f : ℚ→ℚ) (zero : f 0=0) (positive : 0<f 1)
    (mono : MonotoneOn f (Set.Icc 0 1)) (concave : ConcaveOn ℚ (Set.Icc 0 1) f) :
    Downhill (ParsimoniousCNF.verifierCNF V x w t) f ↔ Nonempty (Thermal.AcceptingCertificates V x w t) :=
  (downhill_iff _ _ f zero positive mono concave).trans (IsingImprovement.cut_iff_certificate V x w t total)

/-- The proposed deterministic decider receives only the ordinary input.
The response law is fixed for the theorem and the output language needs
no oracle for measuring or preparing a field. -/
theorem p_equals_np_iff (f : ℚ→ℚ) (zero : f 0=0) (positive : 0<f 1)
    (mono : MonotoneOn f (Set.Icc 0 1)) (concave : ConcaveOn ℚ (Set.Icc 0 1) f) :
    PEqualsNP ↔ ∀ (V : Machine) (w t : Polynomial ℕ),
      (∀ x,Thermal.TotalAt V x (w.eval x.length) (t.eval x.length)) →
      ∃ L : Language,InP L ∧ ∀ x,L x=true ↔ Downhill (ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)) f := by
  have word (V : Machine) (w t : Polynomial ℕ) (x : Word) :
      IsingImprovement.language V w t x=true ↔ Downhill (ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)) f := by
    rw [IsingImprovement.language,decide_eq_true_eq]
    exact (downhill_iff _ _ f zero positive mono concave).symm
  rw [IsingImprovement.p_equals_np_iff_improvement]
  constructor
  · intro solve V w t total
    exact ⟨_,solve V w t total,word V w t⟩
  · intro solve V w t total
    obtain ⟨L,fast,accept⟩ := solve V w t total
    have eq : L=IsingImprovement.language V w t := funext fun x =>
      Bool.eq_iff_iff.mpr ((accept x).trans (word V w t x).symm)
    exact eq ▸ fast

end PhysicalPnp.SignedCutConcaveResponse
