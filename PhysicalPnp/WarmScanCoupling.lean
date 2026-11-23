import PhysicalPnp.RandomScanLaws
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic

/-! The two heat-bath chains choose the same site and share a threshold coin.
The finite four-outcome law is a coupling even when their conditional probabilities differ. -/

namespace PhysicalPnp.WarmScanCoupling

open GibbsLastUpdate (Spins Coins one)
open GibbsBarrier (Kernel average)
open GibbsSingleSpin (Law)
open RandomScanLaws (atTime)
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The four masses are the interval lengths obtained by cutting the unit interval at p and q. -/
def joint (p q : ℝ) : Bool → Bool → ℝ
  | false,false => 1-max p q
  | false,true => max (q-p) 0
  | true,false => max (p-q) 0
  | true,true => min p q

theorem joint_nonneg {p q : ℝ} (hp : p∈Set.Icc (0:ℝ) 1) (hq : q∈Set.Icc (0:ℝ) 1) (b c : Bool) :
    0≤joint p q b c := by
  obtain ⟨p0,p1⟩ := hp
  obtain ⟨q0,q1⟩ := hq
  cases b <;> cases c <;> simp only [joint,min_def,max_def] <;> split_ifs <;> linarith

theorem joint_left (p q : ℝ) (b : Bool) : (∑ c, joint p q b c) = if b then p else 1-p := by
  cases b <;> simp only [Fintype.sum_bool,joint,min_def,max_def,Bool.false_eq_true,if_false,if_true] <;> split_ifs <;> linarith

theorem joint_right (p q : ℝ) (c : Bool) : (∑ b, joint p q b c) = if c then q else 1-q := by
  cases c <;> simp only [Fintype.sum_bool,joint,min_def,max_def,Bool.false_eq_true,if_false,if_true] <;> split_ifs <;> linarith

theorem joint_total (p q : ℝ) : (∑ bc : Bool×Bool, joint p q bc.1 bc.2)=1 := by
  rw [Fintype.sum_prod_type]
  change (∑ b, ∑ c, joint p q b c)=1
  simp_rw [joint_left]
  simp only [Fintype.sum_bool,Bool.false_eq_true,if_false,if_true]
  ring

def diff (b c : Bool) : ℝ := if b=c then 0 else 1

theorem joint_disagreement (p q : ℝ) : (∑ bc : Bool×Bool, joint p q bc.1 bc.2*diff bc.1 bc.2)=|p-q| := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,diff,joint,reduceCtorEq,if_true,if_false,mul_zero,mul_one,
    zero_add,add_zero,max_def,abs]
  split_ifs <;> linarith

omit [Fintype V] [DecidableEq V] in
private theorem coin_false (C : Coins V) (i : V) (x : Spins V) :
    C.prob i x false = 1-C.prob i x true := by
  have h := C.normalized i x
  rw [Fintype.sum_bool] at h
  linarith

omit [Fintype V] [DecidableEq V] in
private theorem coin_mem (C : Coins V) (i : V) (x : Spins V) :
    C.prob i x true ∈ Set.Icc (0:ℝ) 1 := by
  have f := C.nonneg i x false
  rw [coin_false] at f
  exact ⟨C.nonneg _ _ _,by linarith⟩

abbrev Pair (V : Type*) := Spins V × Spins V
def after (i : V) (xy : Pair V) (bc : Bool × Bool) : Pair V := (Function.update xy.1 i bc.1,Function.update xy.2 i bc.2)

def site (C : Coins V) (i : V) : Kernel (Pair V) where
  prob xy dest := ∑ bc : Bool × Bool, if dest=after i xy bc then joint (C.prob i xy.1 true) (C.prob i xy.2 true) bc.1 bc.2 else 0
  nonneg xy dest := Finset.sum_nonneg fun bc _ => by
    split <;> first | exact le_rfl | exact joint_nonneg (coin_mem _ _ _) (coin_mem _ _ _) _ _
  total xy := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,joint_total]

theorem site_average (C : Coins V) (i : V) (f : Pair V → ℝ) (xy : Pair V) :
    average (site C i) f xy = ∑ bc : Bool×Bool, joint (C.prob i xy.1 true) (C.prob i xy.2 true) bc.1 bc.2 * f (after i xy bc) := by
  simp only [average,site,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem site_left (C : Coins V) (i : V) (f : Spins V → ℝ) (xy : Pair V) :
    average (site C i) (fun t => f t.1) xy=one C i f xy.1 := by
  rw [site_average,Fintype.sum_prod_type]
  simp only [after,← Finset.sum_mul,joint_left]
  apply Finset.sum_congr rfl
  intro b _
  cases b <;> simp [coin_false]

theorem site_right (C : Coins V) (i : V) (f : Spins V → ℝ) (xy : Pair V) :
    average (site C i) (fun t => f t.2) xy=one C i f xy.2 := by
  rw [site_average,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [after,← Finset.sum_mul,joint_right]
  apply Finset.sum_congr rfl
  intro b _
  cases b <;> simp [coin_false]

def uniform (V : Type*) [Fintype V] [Nonempty V] : Law V where
  p _ := 1/(Fintype.card V:ℝ)
  nonneg _ := by positivity
  total := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,one_div]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

def shared (C : Coins V) (law : Law V) : Kernel (Pair V) := GibbsSingleSpin.mixture law (site C)

theorem left_marginal (E : Spins V → ℕ) {z : ℝ} (pos : 0<z) (law : Law V) (f : Spins V → ℝ) (xy : Pair V) :
    average (shared (GibbsHeatCoins.coins E pos) law) (fun t => f t.1) xy =
      average (GibbsSingleSpin.randomScan E pos law) f xy.1 := by
  rw [shared,← RandomScanLaws.mixture_average,GibbsSingleSpin.randomScan,← RandomScanLaws.mixture_average]
  simp only [site_left,GibbsHeatCoins.one_eq]

theorem right_marginal (E : Spins V → ℕ) {z : ℝ} (pos : 0<z) (law : Law V) (f : Spins V → ℝ) (xy : Pair V) :
    average (shared (GibbsHeatCoins.coins E pos) law) (fun t => f t.2) xy =
      average (GibbsSingleSpin.randomScan E pos law) f xy.2 := by
  rw [shared,← RandomScanLaws.mixture_average,GibbsSingleSpin.randomScan,← RandomScanLaws.mixture_average]
  simp only [site_right,GibbsHeatCoins.one_eq]

def distance (xy : Pair V) : ℝ := hammingDist xy.1 xy.2

omit [DecidableEq V] in
theorem distance_sum (xy : Pair V) : distance xy = ∑ i, diff (xy.1 i) (xy.2 i) := by
  rw [distance,hammingDist,Finset.card_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases same : xy.1 i=xy.2 i <;> simp [diff,same]

theorem distance_after (i : V) (xy : Pair V) (bc : Bool×Bool) :
    distance (after i xy bc) = distance xy-diff (xy.1 i) (xy.2 i)+diff bc.1 bc.2 := by
  have difference (j : V) :
      diff ((after i xy bc).1 j) ((after i xy bc).2 j)-diff (xy.1 j) (xy.2 j) =
        if j=i then diff bc.1 bc.2-diff (xy.1 i) (xy.2 i) else 0 := by
    by_cases same : j=i <;> simp [after,Function.update_apply,same]
  have tally := Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _ => difference j)
  rw [Finset.sum_sub_distrib,← distance_sum (after i xy bc),← distance_sum xy] at tally
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true] at tally
  linarith

theorem site_distance (C : Coins V) (i : V) (xy : Pair V) :
    average (site C i) distance xy = distance xy-diff (xy.1 i) (xy.2 i)+|C.prob i xy.1 true-C.prob i xy.2 true| := by
  rw [site_average]
  simp only [distance_after,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,joint_total,one_mul,joint_disagreement]

def Influence (C : Coins V) (a : ℝ) := ∀ x y : Spins V,
  (∑ i, |C.prob i x true - C.prob i y true|) ≤ a * hammingDist x y

def rate (n : ℕ) (a : ℝ) := 1-(1-a)/(n:ℝ)

theorem rate_nonneg {n : ℕ} (size : 0<n) {a : ℝ} (stable : 0≤a) : 0≤rate n a := by
  have lo : (1:ℝ)≤n := by exact_mod_cast size
  unfold rate
  apply sub_nonneg.mpr
  exact (div_le_one (by positivity)).mpr (by linarith)

theorem one_step [Nonempty V] (C : Coins V) (a : ℝ) (stable : Influence C a) (xy : Pair V) :
    average (shared C (uniform V)) distance xy ≤ rate (Fintype.card V) a * distance xy := by
  let n : ℝ := Fintype.card V
  have pos : 0<n := by dsimp [n]; exact_mod_cast (Fintype.card_pos : 0<Fintype.card V)
  have formula : average (shared C (uniform V)) distance xy =
      (n*distance xy-distance xy+(∑ i, |C.prob i xy.1 true-C.prob i xy.2 true|))/n := by
    rw [shared,← RandomScanLaws.mixture_average]
    simp only [uniform,site_distance,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← distance_sum]
    change 1/n*_= _/n
    ring
  rw [formula,div_le_iff₀ pos]
  have sum := stable xy.1 xy.2
  change _ ≤ a*distance xy at sum
  calc
    _ ≤ n*distance xy-distance xy+a*distance xy := by linarith
    _ = _ := by change _=(1-(1-a)/n)*distance xy*n; field_simp; ring

private theorem average_scalar {X : Type*} [Fintype X] (K : Kernel X) (c : ℝ) (f : X → ℝ) (x : X) :
    average K (fun y => c*f y) x = c * average K f x := by
  simp only [average,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem iter_distance [Nonempty V] (C : Coins V) {a : ℝ} (nonneg : 0≤a) (stable : Influence C a)
    (t : ℕ) (xy : Pair V) :
    atTime (shared C (uniform V)) t distance xy ≤ rate (Fintype.card V) a ^ t * distance xy := by
  induction t generalizing xy with
  | zero => simp [atTime]
  | succ t ih =>
    have one := one_step C a stable xy
    have pos := rate_nonneg (n:=Fintype.card V) Fintype.card_pos nonneg
    calc
      _ ≤ _ := RandomScanLaws.average_mono _ (fun w => ih w) xy
      _ = _ := average_scalar _ _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left one (pow_nonneg pos t)
      _ = _ := by rw [pow_succ]; ring

theorem iter_left (E : Spins V → ℕ) {z : ℝ} (pos : 0<z) (law : Law V) (t : ℕ) (f : Spins V → ℝ) (xy : Pair V) :
    atTime (shared (GibbsHeatCoins.coins E pos) law) t (fun w => f w.1) xy =
      atTime (GibbsSingleSpin.randomScan E pos law) t f xy.1 := by
  induction t generalizing xy with
  | zero => rfl
  | succ t ih => simp only [atTime,funext ih,left_marginal]

theorem iter_right (E : Spins V → ℕ) {z : ℝ} (pos : 0<z) (law : Law V) (t : ℕ) (f : Spins V → ℝ) (xy : Pair V) :
    atTime (shared (GibbsHeatCoins.coins E pos) law) t (fun w => f w.2) xy =
      atTime (GibbsSingleSpin.randomScan E pos law) t f xy.2 := by
  induction t generalizing xy with
  | zero => rfl
  | succ t ih => simp only [atTime,funext ih,right_marginal]

end

end PhysicalPnp.WarmScanCoupling
