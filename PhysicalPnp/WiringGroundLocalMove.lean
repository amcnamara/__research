import PhysicalPnp.WiringGroundLocalPath

/-! The first illegal step has an exact cost. Updating one integer changes
three distinct row sums. Under equal weights for squared site amplitudes and
squared row residuals, the signed state is a strict one-site local minimum
and the explicit path attains its two-unit escape barrier. -/

namespace PhysicalPnp.WiringGroundLocal

open SharingCircle (rot straight)
open WiringCurve.Blocks (pos addresses)
open WiringIntegerGround (energy)
open private turn0 turn1 turn2 from PhysicalPnp.WiringCurveBlocks

private theorem lane_ne {j k : Fin (r+1)} {a b : Fin 3} (ne : a≠b) : pos j a≠pos k b := by
  intro h
  exact ne (congrArg Prod.snd ((addresses r).injective (show addresses r (j,a)=addresses r (k,b) from h)))

private theorem distinct (i : Fin (3*r+3)) :
    i≠rot _ i ∧ i≠straight _ i ∧ rot _ i≠straight _ i := by
  obtain ⟨⟨j,l⟩,rfl⟩ := (addresses r).surjective i
  change pos j l≠rot _ (pos j l) ∧ pos j l≠straight _ (pos j l) ∧ _
  rcases lane_cases l with rfl|rfl|rfl <;>
    simp only [straight,Equiv.trans_apply,show (addresses r) (j,0)=pos j 0 from rfl,
      show (addresses r) (j,1)=pos j 1 from rfl,show (addresses r) (j,2)=pos j 2 from rfl,turn0,turn1,turn2] <;>
    exact ⟨lane_ne (by decide),lane_ne (by decide),lane_ne (by decide)⟩

private theorem squares [DecidableEq α] (d : ℤ) (p i j k : α) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    ((if i=p then d else 0)+(if j=p then d else 0)+(if k=p then d else 0))^2=
    (if i=p then d^2 else 0)+(if j=p then d^2 else 0)+(if k=p then d^2 else 0) := by
  by_cases hi : i=p
  · have hj : j≠p := fun h=>ij (hi.trans h.symm)
    have hk : k≠p := fun h=>ik (hi.trans h.symm)
    simp [hi,hj,hk]
  by_cases hj : j=p
  · have hk : k≠p := fun h=>jk (hj.trans h.symm)
    simp [hi,hj,hk]
  by_cases hk : k=p <;> simp [hi,hj,hk]

theorem update_cost (x : State r) (good : Feasible x) (p : Fin (3*r+3)) (v : ℤ) :
    mismatch (Function.update x p v)=3*(v-x p)^2 := by
  let d := v-x p
  let inc (i : Fin (3*r+3)) := if i=p then d^2 else 0
  have updated (i) : Function.update x p v i=x i+(if i=p then d else 0) := by
    by_cases h : i=p <;> simp [Function.update_apply,h,d]
  have row (i : Fin (3*r+3)) : (residual (Function.update x p v) i)^2=
      inc i+inc (rot _ i)+inc (straight _ i) := by
    have h : residual (Function.update x p v) i=
        (if i=p then d else 0)+(if rot _ i=p then d else 0)+(if straight _ i=p then d else 0) := by
      simp only [residual,updated];linarith only [good i]
    obtain ⟨ab,ac,bc⟩ := distinct i
    rw [h];exact squares d p i _ _ ab ac bc
  rw [mismatch]
  simp only [row,Finset.sum_add_distrib,Equiv.sum_comp (rot _) inc,Equiv.sum_comp (straight _) inc]
  have single : (∑i,inc i)=d^2 := by simp [inc]
  rw [single]; change d^2+d^2+d^2=3*d^2;ring

theorem update_energy (x : State r) (p : Fin (3*r+3)) (v : ℤ) :
    energy (Function.update x p v)=energy x+v^2-(x p)^2 := by
  have term (i : Fin (3*r+3)) : ((Function.update x p v) i)^2=
      (x i)^2+(if i=p then v^2-(x p)^2 else 0) := by
    by_cases h : i=p <;> simp [Function.update_apply,h]
  simp only [energy,term,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

theorem unit_move_cost (x y : State r) (good : Feasible x) (step : hammingDist x y=1) :
    ∃p, y p≠x p ∧ y=Function.update x p (y p) ∧ mismatch y=3*(y p-x p)^2 := by
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp step
  have change_ (i) : x i≠y i ↔ i=p := by
    have h := Finset.ext_iff.mp hp i
    simpa using h
  have hy : y=Function.update x p (y p) := by
    funext i
    by_cases h : i=p
    · subst i;simp
    · rw [Function.update_of_ne h];exact (not_ne_iff.mp ((change_ i).not.mpr h)).symm
  exact ⟨p,((change_ p).mpr rfl).symm,hy,(congrArg mismatch hy).trans (update_cost x good _ _)⟩

theorem first_mismatch (x y : State r) (good : Feasible x) (step : hammingDist x y=1) :
    3≤mismatch y := by
  obtain ⟨p,ne,_,h⟩ := unit_move_cost x y good step
  have pos := sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
  omega

def soft (x : State r) : ℤ := energy x+mismatch x

private theorem signed_unit (r : ℕ) (p : Fin (3*r+3)) : signed r p = -1 ∨ signed r p=1 := by
  obtain ⟨⟨j,l⟩,rfl⟩ := (addresses r).surjective p
  change signed r (pos j l) = -1 ∨ signed r (pos j l) = 1
  rcases lane_cases l with rfl|rfl|rfl <;> simp [signed]

/-- Charging both costs with coefficient one makes every initial move cost
at least two. The path's first step attains that barrier. -/
theorem first_barrier (r : ℕ) (y : State r) (step : hammingDist (signed r) y=1) :
    soft (signed r)+2≤soft y := by
  obtain ⟨p,apart,hy,cost⟩ := unit_move_cost _ _ (signed_feasible r) step
  have jump : 1≤(y p-signed r p)^2 := by
    have nz : y p-signed r p≠0 := sub_ne_zero.mpr apart
    have pos := sq_pos_of_ne_zero nz;omega
  have unit_ : (signed r p)^2=1 := by rcases signed_unit r p with h|h <;> rw [h] <;> decide
  have amplitude := (congrArg energy hy).trans (update_energy ..)
  rw [soft,soft,feasible_cost _ (signed_feasible r),cost,amplitude,unit_]
  linarith only [jump,sq_nonneg (y p)]

theorem path_barrier (r t : ℕ) (bound : t≤2*(r+1)) :
    soft (path r t)≤soft (signed r)+2 ∧ soft (path r 1)=soft (signed r)+2 := by
  have initial : energy (signed r)=3*((r:ℤ)+1) := by
    have h := path_energy r 0 (Nat.zero_le _)
    rw [(endpoints r).1] at h;simpa using h
  have first_ := path_energy r 1 (by omega)
  simp only [soft,feasible_cost _ (signed_feasible r),initial,path_energy r t bound,first_,
    path_cost r t bound,path_cost r 1 (by omega)]
  split_ifs <;> omega

set_option maxRecDepth 4096 in
/-- Direct evaluation of both costs on the twelve-station ring. -/
theorem four_blocks : (List.range 9).map (fun t=>(mismatch (path 3 t),energy (path 3 t)))=
    [(0,12),(3,11),(2,10),(3,9),(2,8),(3,7),(2,6),(3,5),(0,4)] := by decide +kernel

end PhysicalPnp.WiringGroundLocal
