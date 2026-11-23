import PhysicalPnp.WarmBoundaryTransmissionPlans

/-! Compare two different finite Gibbs laws at one common temperature.
Updating one site with a shared threshold preserves both stationary marginals.
A coupling of least mean Hamming distance therefore satisfies every local
disagreement inequality at once. -/
namespace PhysicalPnp.WarmBoundaryTransmission

open GibbsBarrier (Kernel average mass)
open GibbsLastUpdate (Coins Spins one)
open WarmScanCoupling (Pair joint after diff)
open private coin_false coin_mem from PhysicalPnp.WarmScanCoupling
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

private def mixedSite (C D : Coins V) (i : V) : Kernel (Pair V) where
  prob xy dest := ∑bc : Bool×Bool,if dest=after i xy bc then joint (C.prob i xy.1 true) (D.prob i xy.2 true) bc.1 bc.2 else 0
  nonneg xy dest := Finset.sum_nonneg (fun bc _=>by split <;> first | exact le_rfl | exact WarmScanCoupling.joint_nonneg (coin_mem ..) (coin_mem ..) _ _)
  total xy := by rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,WarmScanCoupling.joint_total]

private theorem mixed_mean (C D : Coins V) (i : V) (f : Pair V→ℝ) (xy : Pair V) :
    average (mixedSite C D i) f xy=∑bc : Bool×Bool,joint (C.prob i xy.1 true) (D.prob i xy.2 true) bc.1 bc.2*f (after i xy bc) := by
  simp only [average,mixedSite,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]

private theorem left_mean (C D : Coins V) (i : V) (f : Spins V→ℝ) (xy : Pair V) :
    average (mixedSite C D i) (fun p=>f p.1) xy=one C i f xy.1 := by
  rw [mixed_mean,Fintype.sum_prod_type]
  simp only [after,←Finset.sum_mul,WarmScanCoupling.joint_left]
  exact Finset.sum_congr rfl (fun b _=>by cases b <;> simp [coin_false])

private theorem right_mean (C D : Coins V) (i : V) (f : Spins V→ℝ) (xy : Pair V) :
    average (mixedSite C D i) (fun p=>f p.2) xy=one D i f xy.2 := by
  rw [mixed_mean,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [after,←Finset.sum_mul,WarmScanCoupling.joint_right]
  exact Finset.sum_congr rfl (fun b _=>by cases b <;> simp [coin_false])

private theorem stationary_site (E : Spins V→ℕ) {z : ℝ} (positive : 0<z) (i : V) (f : Spins V→ℝ) :
    mass (law E positive).p (one (GibbsHeatCoins.coins E positive) i f)=mass (law E positive).p f := by
  let w (s : Spins V) := z^(E s)
  let K := GibbsSingleSpin.site E positive i
  have normalize (g : Spins V→ℝ) : mass (law E positive).p g=mass w g/(∑s,w s) := by
    simp only [mass,law,div_mul_eq_mul_div,←Finset.sum_div,w]
  rw [normalize,normalize]
  congr 1
  simp only [mass,GibbsHeatCoins.one_eq,average,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [show (∑x,w x*((GibbsSingleSpin.site E positive i).prob x y*f y))=(∑x,w x*K.prob x y)*f y by simp [K,Finset.sum_mul,mul_assoc]]
  exact congrArg (· * f y) (GibbsSingleSpin.site_preserves E positive i y)

private theorem refresh (E F : Spins V→ℕ) {z : ℝ} (pos : 0<z) (c : Pair V→ℝ) (ok : Legal (law E pos) (law F pos) c) (i : V) :
    Legal (law E pos) (law F pos) (advance (mixedSite (GibbsHeatCoins.coins E pos) (GibbsHeatCoins.coins F pos) i) c) := by
  apply legal_of _ _ _ (advance_nonneg _ ok.1.1)
  constructor
  · intro f
    rw [advance_mean]
    unfold mass
    simp only [left_mean]
    exact (ok.2.1 _).trans (stationary_site E pos i f)
  · intro f
    rw [advance_mean]
    unfold mass
    simp only [right_mean]
    exact (ok.2.2 _).trans (stationary_site F pos i f)

def delta (c : Pair V→ℝ) (i : V) := mass c (fun p=>diff (p.1 i) (p.2 i))

private theorem delta_other (C D : Coins V) (i j : V) (ne : j≠i) (c : Pair V→ℝ) :
    delta (advance (mixedSite C D i) c) j=delta c j := by
  rw [delta,delta,advance_mean]
  apply congrArg (mass c)
  funext p
  simp only [mixed_mean,after,Function.update_of_ne ne,←Finset.sum_mul,WarmScanCoupling.joint_total,one_mul]

private theorem delta_site (C D : Coins V) (i : V) (c : Pair V→ℝ) :
    delta (advance (mixedSite C D i) c) i=mass c (fun p=>|C.prob i p.1 true-D.prob i p.2 true|) := by
  rw [delta,advance_mean]
  apply congrArg (mass c)
  funext p
  simp only [mixed_mean,after,Function.update_self,WarmScanCoupling.joint_disagreement]

private theorem total_distance (c : Pair V→ℝ) : mass c WarmScanCoupling.distance=∑i,delta c i := by
  simp only [mass,WarmScanCoupling.distance_sum,Finset.mul_sum,delta]
  exact Finset.sum_comm

/-- An optimal coupling satisfies the local comparison for all free sites
simultaneously, even when the energies of the two ensembles differ. -/
theorem local_comparison (E F : Spins V→ℕ) {z : ℝ} (pos : 0<z) :
    ∃c : Pair V→ℝ, Legal (law E pos) (law F pos) c ∧ ∀i,delta c i≤
      mass c (fun p=>|(GibbsHeatCoins.coins E pos).prob i p.1 true-(GibbsHeatCoins.coins F pos).prob i p.2 true|) := by
  obtain ⟨c,ok,least⟩ := optimal (law E pos) (law F pos) WarmScanCoupling.distance
  refine ⟨c,ok,?_⟩
  intro i
  let C := GibbsHeatCoins.coins E pos
  let D := GibbsHeatCoins.coins F pos
  let a := advance (mixedSite C D i) c
  have low := least a (refresh E F pos c ok i)
  rw [total_distance,total_distance] at low
  have sum : (∑j,(delta a j-delta c j))=delta a i-delta c i := by
    apply Finset.sum_eq_single i
    · intro j _ ne
      exact sub_eq_zero.mpr (delta_other C D i j ne c)
    · simp
  have nonneg : 0≤∑j,(delta a j-delta c j) := by rw [Finset.sum_sub_distrib]; exact sub_nonneg.mpr low
  rw [sum] at nonneg
  exact (sub_nonneg.mp nonneg).trans_eq (delta_site C D i c)

theorem probability_difference (E F : Spins V→ℕ) {z : ℝ} (pos : 0<z) (c : Pair V→ℝ) (ok : Legal (law E pos) (law F pos) c) (i : V) :
    |GibbsPatterns.probability E z (fun x=>x i=true)-GibbsPatterns.probability F z (fun x=>x i=true)|≤delta c i := by
  let a (x : Spins V) := GibbsBarrier.mark (fun s : Spins V=>s i=true) x
  have probs (H : Spins V→ℕ) : GibbsPatterns.probability H z (fun x=>x i=true)=mass (law H pos).p a := by
    rw [law_event]
    simp only [GibbsPatterns.probability,GibbsPatterns.mass,if_true]
    congr 1
    exact Finset.sum_congr rfl (fun x _=>by by_cases yes : x i=true <;> simp only [yes,if_true,if_false])
  have pt (p : Pair V) : |a p.1-a p.2|≤diff (p.1 i) (p.2 i) := by
    cases hx : p.1 i <;> cases hy : p.2 i <;> norm_num [a,GibbsBarrier.mark,diff,hx,hy]
  rw [probs,probs,←ok.2.1,←ok.2.2]
  unfold mass delta
  simp only [←Finset.sum_sub_distrib,←mul_sub]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun p _=>by
    rw [abs_mul,abs_of_nonneg (ok.1.1 p)]
    exact mul_le_mul_of_nonneg_left (pt p) (ok.1.1 p)))

end
end PhysicalPnp.WarmBoundaryTransmission
