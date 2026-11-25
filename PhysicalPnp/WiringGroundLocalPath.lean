import PhysicalPnp.WiringGroundLocal

/-! An explicit sequence of unit-amplitude changes on the straight ring.
The first two lanes of each successive block are set to zero. A partial
block leaves three unit row residuals. A complete proper prefix leaves
two unit residuals at its boundary. -/

namespace PhysicalPnp.WiringGroundLocal

open SharingCircle (rot)
open WiringCurve.Blocks (pos addresses)
open WiringIntegerGround (energy)

theorem sum_blocks [AddCommMonoid A] (f : Fin (3*r+3)→A) :
    (∑i,f i)=∑j : Fin (r+1), (f (pos j 0)+f (pos j 1)+f (pos j 2)) := by
  rw [←(addresses r).sum_comp f,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  exact Fin.sum_univ_three _

private def level (q : ℕ) (j : Fin k) : ℤ := if j.val<q then 1 else 0

private def spike (p j : Fin k) : ℤ := if j=p then 1 else 0

private theorem spike_sum (p : Fin k) : (∑j : Fin k,spike p j)=1 := by simp [spike]

private theorem increase (q j : Fin k) : level (q.val+1) j=level q.val j+spike q j := by
  simp only [level,spike,Fin.ext_iff];split_ifs <;> omega

private theorem difference (q j : Fin k) : (level (q.val+1) j-level q.val j)^2=spike q j := by
  rw [increase];unfold spike;split_ifs <;> ring

private theorem wrap (q j : Fin (r+1)) :
    (level (q.val+1) (rot _ j)-level q.val j)^2=spike (Fin.last r) j := by
  by_cases last : j=Fin.last r
  · subst j;simp [level,spike,rot,finRotate_last,show ¬r<q.val by omega]
  · have next_ : (rot _ j).val=j.val+1 := coe_finRotate_of_ne_last last
    simp only [level,next_,Nat.add_lt_add_iff_right,spike,if_neg last,sub_self,zero_pow,ne_eq,
      OfNat.ofNat_ne_zero,not_false_eq_true]

private theorem boundary (q : ℕ) (positive : 0<q) (bounded : q<r+1) (j : Fin (r+1)) :
    (level q (rot _ j)-level q j)^2=spike (Fin.last r) j + spike ⟨q-1,by omega⟩ j := by
  by_cases last : j=Fin.last r
  · subst j
    have diff : Fin.last r ≠ (⟨q-1,by omega⟩ : Fin (r+1)) := fun h=>by
      have eq := congrArg Fin.val h;change r=q-1 at eq;omega
    simp [level,spike,rot,finRotate_last,positive,diff,show ¬r<q by omega]
  · have next_ : (rot _ j).val=j.val+1 := coe_finRotate_of_ne_last last
    simp only [level,next_,spike,if_neg last,zero_add,Fin.ext_iff]
    split_ifs <;> first | decide | omega

/-- The first u blocks have updated lane 0. The first v have updated lane 1.
The schedule always uses u=v or u=v+1. -/
def mix (r u v : ℕ) : State r := place r fun j=>![-1+level u j,1-level v j,1]

private theorem mix0 (r u v : ℕ) (j : Fin (r+1)) : mix r u v (pos j 0) = -1+level u j := by
  rw [mix,place_pos];rfl
private theorem mix1 (r u v : ℕ) (j : Fin (r+1)) : mix r u v (pos j 1) = 1-level v j := by
  rw [mix,place_pos];rfl
private theorem mix2 (r u v : ℕ) (j : Fin (r+1)) : mix r u v (pos j 2) = 1 := by
  rw [mix,place_pos];rfl

private theorem mix_windows (r u v : ℕ) (j : Fin (r+1)) :
    residual (mix r u v) (pos j 0)=level u j-level v j ∧
    residual (mix r u v) (pos j 1)=level u (rot _ j)-level v j ∧
    residual (mix r u v) (pos j 2)=level u (rot _ j)-level v (rot _ j) := by
  obtain ⟨a,b,c⟩ := windows (mix r u v) j
  simp only [mix0,mix1,mix2] at a b c;constructor <;> omega

theorem mix_cost (r u v : ℕ) : mismatch (mix r u v)=
    2*(∑j : Fin (r+1),(level u j-level v j)^2) +
    ∑j : Fin (r+1),(level u (rot _ j)-level v j)^2 := by
  rw [mismatch,sum_blocks]
  simp only [(mix_windows ..).1,(mix_windows ..).2.1,(mix_windows ..).2.2,Finset.sum_add_distrib]
  have same : (∑j : Fin (r+1),(level u (rot _ j)-level v (rot _ j))^2)=
      ∑j : Fin (r+1),(level u j-level v j)^2 :=
    Equiv.sum_comp (rot (r+1)) (fun j=>(level u j-level v j)^2)
  rw [same]
  ring

theorem mix_start (r : ℕ) : mix r 0 0=signed r := by
  funext i
  obtain ⟨⟨j,l⟩,rfl⟩ := (addresses r).surjective i
  change mix r 0 0 (pos j l)=signed r (pos j l)
  rcases lane_cases l with rfl|rfl|rfl <;> simp [mix0,mix1,mix2,level,signed]

theorem mix_finish (r : ℕ) : mix r (r+1) (r+1)=boolean r := by
  funext i
  obtain ⟨⟨j,l⟩,rfl⟩ := (addresses r).surjective i
  change mix r _ _ (pos j l)=boolean r (pos j l)
  rcases lane_cases l with rfl|rfl|rfl <;> simp [mix0,mix1,mix2,level,j.isLt,boolean]

theorem feasible_cost (x : State r) (good : Feasible x) : mismatch x=0 := by
  simp [mismatch,(row_zero x).mpr good]

theorem whole_cost (r q : ℕ) (h : q≤r+1) :
    mismatch (mix r q q)=if q=0 ∨ q=r+1 then 0 else 2 := by
  by_cases end_ : q=0 ∨ q=r+1
  · rw [if_pos end_]
    rcases end_ with rfl|rfl
    · rw [mix_start];exact feasible_cost _ (signed_feasible _)
    · rw [mix_finish];exact feasible_cost _ (boolean_feasible _)
  · rw [if_neg end_,mix_cost]
    simp only [sub_self,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,Finset.sum_const_zero,
      mul_zero,zero_add]
    simp only [boundary (r:=r) q (by omega) (by omega),Finset.sum_add_distrib,spike_sum]
    norm_num

theorem half_cost (r : ℕ) (q : Fin (r+1)) : mismatch (mix r (q.val+1) q.val)=3 := by
  rw [mix_cost]
  simp only [difference,wrap,spike_sum];decide

def path (r tick : ℕ) : State r := mix r ((tick+1)/2) (tick/2)

theorem even_tick (r q : ℕ) : path r (2*q)=mix r q q := by
  unfold path
  rw [show (2*q+1)/2=q by omega,show 2*q/2=q by omega]

theorem odd_tick (r q : ℕ) : path r (2*q+1)=mix r (q+1) q := by
  unfold path
  rw [show (2*q+1+1)/2=q+1 by omega,show (2*q+1)/2=q by omega]

theorem endpoints (r : ℕ) : path r 0=signed r ∧ path r (2*(r+1))=boolean r :=
  ⟨mix_start r,(even_tick ..).trans (mix_finish r)⟩

theorem path_cost (r t : ℕ) (bound : t≤2*(r+1)) : mismatch (path r t)=
    if t%2=1 then 3 else if t=0 ∨ t=2*(r+1) then 0 else 2 := by
  by_cases odd_ : t%2=1
  · rw [if_pos odd_,show t=2*(t/2)+1 by omega,odd_tick]
    exact half_cost r ⟨t/2,by omega⟩
  · rw [if_neg odd_,show t=2*(t/2) by omega,even_tick,whole_cost _ _ (by omega)]
    split_ifs <;> omega

private theorem level_eq (q j : Fin k) :
    level q.val j=level (q.val+1) j ↔ j≠q := by
  rw [increase];unfold spike;split_ifs <;> omega

private theorem tick0 (r : ℕ) (q : Fin (r+1)) :
    hammingDist (mix r q.val q.val) (mix r (q.val+1) q.val)=1 := by
  rw [distance_sum,sum_blocks]
  simp [mix0,mix1,mix2,level_eq]

private theorem tick1 (r : ℕ) (q : Fin (r+1)) :
    hammingDist (mix r (q.val+1) q.val) (mix r (q.val+1) (q.val+1))=1 := by
  rw [distance_sum,sum_blocks]
  simp [mix0,mix1,mix2,level_eq]

theorem path_step (r t : ℕ) (bound : t<2*(r+1)) : hammingDist (path r t) (path r (t+1))=1 := by
  let q : Fin (r+1) := ⟨t/2,by omega⟩
  by_cases odd_ : t%2=1
  · rw [show t+1=2*(q.val+1) by dsimp [q];omega,show t=2*q.val+1 by dsimp [q];omega,
      even_tick,odd_tick]
    exact tick1 r q
  · rw [show t=2*q.val by dsimp [q];omega,even_tick,odd_tick]
    exact tick0 r q

def broken (x : State r) := (Finset.univ.filter (fun i=>residual x i≠0)).card

private theorem bit_difference (u v : ℕ) (p q : Fin k) :
    -1 ≤ level u p-level v q ∧ level u p-level v q≤1 := by unfold level;split_ifs <;> decide

theorem mix_residual_bound (r u v : ℕ) (i : Fin (3*r+3)) :
    -1 ≤ residual (mix r u v) i ∧ residual (mix r u v) i≤1 := by
  obtain ⟨⟨j,l⟩,rfl⟩ := (addresses r).surjective i
  change -1 ≤ residual _ (pos j l) ∧ residual _ (pos j l)≤1
  obtain ⟨a,b,c⟩ := mix_windows r u v j
  rcases lane_cases l with rfl|rfl|rfl
  · rw [a];exact bit_difference ..
  · rw [b];exact bit_difference ..
  · rw [c];exact bit_difference ..

theorem path_violations (r t : ℕ) :
    (broken (path r t) : ℤ)=mismatch (path r t) := by
  simp only [broken,Finset.card_filter,Nat.cast_sum,mismatch]
  apply Finset.sum_congr rfl
  intro i _
  have range := mix_residual_bound r ((t+1)/2) (t/2) i
  change -1 ≤ residual (path r t) i ∧ residual (path r t) i≤1 at range
  generalize residual (path r t) i=z at range ⊢
  rcases (show z = -1 ∨ z=0 ∨ z=1 by omega) with rfl|rfl|rfl <;> decide

private theorem level_sum (r q : ℕ) (h : q≤r+1) : (∑j : Fin (r+1),level q j)=(q:ℤ) := by
  induction q with
  | zero=>simp [level]
  | succ q ih=>
    let k : Fin (r+1) := ⟨q,by omega⟩
    have inc (j : Fin (r+1)) : level (q+1) j=level q j+spike k j := increase k j
    simp only [inc,Finset.sum_add_distrib,spike_sum,ih (by omega),Nat.cast_succ]

private theorem level_squares (r u v : ℕ) (j : Fin (r+1)) :
    (mix r u v (pos j 0))^2=1-level u j ∧ (mix r u v (pos j 1))^2=1-level v j := by
  rw [mix0,mix1];unfold level;split_ifs <;> decide

theorem mix_energy (r u v : ℕ) (hu : u≤r+1) (hv : v≤r+1) :
    energy (mix r u v)=3*((r:ℤ)+1)-(u:ℤ)-v := by
  rw [energy,sum_blocks]
  simp only [(level_squares ..).1,(level_squares ..).2,mix2,one_pow,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_one,
    level_sum r u hu,level_sum r v hv,Nat.cast_succ]
  ring

/-- The original amplitude objective falls by exactly one at every tick. -/
theorem path_energy (r t : ℕ) (h : t≤2*(r+1)) :
    energy (path r t)=3*((r:ℤ)+1)-(t:ℤ) := by
  rw [path,mix_energy _ _ _ (by omega) (by omega)]
  omega

end PhysicalPnp.WiringGroundLocal
