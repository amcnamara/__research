import PhysicalPnp.RandomScanLaws
import PhysicalPnp.VerifierScheduledDefects

/-! Transient forbidden-pattern bounds under independent random-site scans.
The initial state is arbitrary. Sites are selected with replacement, and the
binary heat-bath draw at the selected site uses the current configuration. -/
namespace PhysicalPnp.GibbsRandomDefects

open GibbsSingleSpin (Law)
open GibbsLastUpdate (Spins Coins Forbids)
open GibbsBarrier (mark hit)
open RandomScanLaws (atTime lists)
open ScanOccupancy (many seen)
open LocalReferenceSpin (Formula)
open VerifierScheduledDefects (sites wanted Better)
open IsingTwoTrackVerifier (order energy State)
open IsingPatchLayout (Spin)
noncomputable section

variable {V J : Type*} [Fintype V] [DecidableEq V]

private def discount (η : ℝ) (S U : Finset V) := 1-η^S.card*seen S U

omit [Fintype V] in
private theorem discount_pos {η : ℝ} (lo : 0≤η) (hi : η≤1) (S U : Finset V) :
    0≤discount η S U := by
  by_cases full : S⊆U
  · simpa [discount,seen,full] using pow_le_one₀ lo hi (n:=S.card)
  · simp [discount,seen,full]

omit [Fintype V] in
private theorem discount_local (η : ℝ) (S : Finset V) : ScanOccupancy.Depends S (discount η S) := by
  intro i notIn U
  have eq : S⊆insert i U ↔ S⊆U := by
    constructor
    · intro incl v mem
      exact (Finset.mem_insert.mp (incl mem)).resolve_left (fun h => notIn (h ▸ mem))
    · exact fun h => h.trans (Finset.subset_insert i U)
  simp only [discount,seen,eq]

omit [Fintype V] in
private theorem discount_decr {η : ℝ} (lo : 0≤η) (S : Finset V) : Antitone (discount η S) := by
  intro U W incl
  by_cases full : S⊆U
  · simp [discount,seen,full,full.trans incl]
  · by_cases next : S⊆W <;> simp [discount,seen,full,next,pow_nonneg lo]

omit [Fintype V] in
/-- A partially covered deterministic schedule is discounted once per
entirely visited block. Unvisited blocks contribute a factor of one. -/
private theorem fixed_bound (K : Coins V) {η : ℝ} (lo : 0≤η) (hi : η≤1)
    (minor : ∀ i x b,η≤K.prob i x b) (S : J→Finset V) (w : J→Spins V) (B : Finset J)
    (sep : ∀ a∈B,∀ b∈B,a≠b → Disjoint (S a) (S b)) (goal : Spins V→Prop) [DecidablePred goal]
    (forbidden : Forbids goal S w B) (L : List V) (x : Spins V) :
    GibbsLastUpdate.run K L (mark goal) x ≤ ∏j∈B,discount η (S j) L.toFinset := by
  classical
  let complete := B.filter (fun j => S j⊆L.toFinset)
  have h := GibbsLastUpdate.covered K lo hi minor S w complete
    (fun i hi j hj => sep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1) goal
    (fun y hy j hj => forbidden y hy j (Finset.mem_filter.mp hj).1) L
    (fun j hj => (Finset.mem_filter.mp hj).2) x
  apply h.trans_eq
  rw [Finset.prod_filter]
  exact Finset.prod_congr rfl (fun j _ => by by_cases full : S j⊆L.toFinset <;> simp [discount,seen,full])

private theorem one_block (law : Law V) (ℓ m : ℕ) {η q : ℝ} (ηlo : 0≤η) (qlo : 0≤q) (qhi : q≤1)
    (S : Finset V) (sz : S.card=m) (rate : ∀ i∈S,q≤law.p i) :
    many law (m*ℓ) (discount η S) ∅ ≤ 1-η^m*(1-(1-q)^ℓ)^m := by
  have h := ScanOccupancy.coupon law ℓ S.toList qlo qhi (by simpa using rate) ∅
  simp only [Finset.length_toList,Finset.toList_toFinset,sz] at h
  have scaled := ScanOccupancy.many_affine law (m*ℓ) 1 (-η^m) (seen S) ∅
  have eq : discount η S = fun U => 1+(-η^m)*seen S U := by
    funext U; simp [discount,sz,sub_eq_add_neg]
  rw [eq,scaled]
  have := mul_le_mul_of_nonneg_left h (pow_nonneg ηlo m)
  linarith

/-- In m successive windows of ℓ independent draws, each block can be
covered by visiting its sites in a fixed order, one per window. Negative
correlation applies across all disjoint blocks. -/
theorem blocks (E : Spins V→ℕ) {z : ℝ} (hz : 0<z) (law : Law V) {η q : ℝ}
    (lo : 0≤η) (hi : η≤1) (minor : ∀ i x b,η≤(GibbsHeatCoins.coins E hz).prob i x b)
    (qlo : 0≤q) (qhi : q≤1) (ℓ m : ℕ) (S : J→Finset V) (w : J→Spins V) (B : Finset J)
    (sep : ∀ a∈B,∀ b∈B,a≠b → Disjoint (S a) (S b)) (size : ∀ j∈B,(S j).card=m)
    (rate : ∀ j∈B,∀ i∈S j,q≤law.p i) (goal : Spins V→Prop) [DecidablePred goal]
    (forbidden : Forbids goal S w B) (x : Spins V) :
    atTime (GibbsSingleSpin.randomScan E hz law) (m*ℓ) (mark goal) x ≤
      (1-η^m*(1-(1-q)^ℓ)^m)^B.card := by
  classical
  let f (U : Finset V) := ∏j∈B,discount η (S j) U
  rw [← RandomScanLaws.schedule]
  have fixed := RandomScanLaws.lists_mono law (m*ℓ) (fun L =>
    fixed_bound (GibbsHeatCoins.coins E hz) lo hi minor S w B sep goal forbidden L x)
  have visited := RandomScanLaws.lists_seen law (m*ℓ) f ∅
  simp only [Finset.empty_union] at visited
  apply fixed.trans (visited.le.trans _)
  apply (ScanOccupancy.product law (m*ℓ) S (fun j=>discount η (S j)) (fun j=>discount_local η (S j))
    (fun j=>discount_decr lo (S j)) (fun j=>discount_pos lo hi (S j)) B sep ∅).trans
  simpa only [Finset.prod_const] using Finset.prod_le_prod (s:=B)
    (fun j _ => ScanOccupancy.many_nonneg law (m*ℓ) (discount_pos lo hi (S j)) ∅)
    (fun j hj => one_block law ℓ m lo qlo qhi (S j) (size j hj) (rate j hj))

def bound (N : ℕ) (q : ℝ) (ℓ : ℕ) := (1-(1/17:ℝ)^5*(1-(1-q)^ℓ)^5)^IsingPatchDefects.Count N

abbrev kernel (F : Formula d) (law : Law (Spin (order F))) :=
  GibbsSingleSpin.randomScan (energy F) (z:=1/2) (by norm_num) law

/-- From every starting configuration on the actual signed lattice. -/
theorem endpoint (F : Formula d) (law : Law (Spin (order F))) {q : ℝ} (qlo : 0≤q) (qhi : q≤1)
    (rate : ∀ i,q≤law.p i) (ℓ : ℕ) (x : State F) :
    atTime (kernel F law) (5*ℓ) (mark (Better F)) x ≤ bound (order F) q ℓ := by
  have h := blocks (energy F) (z:=1/2) (by norm_num) law (η:=1/17) (by norm_num) (by norm_num)
    (GibbsHeatCoins.patch_minor _) qlo qhi ℓ 5 (sites (order F)) (wanted (order F)) Finset.univ
    (fun i _ j _ => VerifierScheduledDefects.separate _ i j)
    (fun j _ => VerifierScheduledDefects.site_card _ j) (fun _ _ i _ => rate i) _ (VerifierScheduledDefects.forbids F) x
  simpa only [Finset.card_univ,Fintype.card_fin] using h

/-- The early first-hit probability is charged separately. Every subsequent
step adds at most the uniform recent-window endpoint bound. -/
theorem late_hit (F : Formula d) (law : Law (Spin (order F))) {q : ℝ} (qlo : 0≤q) (qhi : q≤1)
    (rate : ∀ i,q≤law.p i) (ℓ t : ℕ) (x : State F) :
    hit (kernel F law) (Better F) (5*ℓ+t) x ≤
      hit (kernel F law) (Better F) (5*ℓ) x+t*bound (order F) q ℓ :=
  RandomScanLaws.late _ _ _ _ _ (endpoint F law qlo qhi rate ℓ) x

end
end PhysicalPnp.GibbsRandomDefects
