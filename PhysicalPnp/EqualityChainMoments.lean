import PhysicalPnp.ClauseSpectralThermal
import PhysicalPnp.DecoratedLayout
import PhysicalPnp.FixedBathWire
import PhysicalPnp.EqualityChainNative

/-! On the actual serialized two-CNF equality chain, the exact first n+1
energy moments of opposite decisions agree. The public native decider for
these same words takes eight transitions. -/

namespace PhysicalPnp.EqualityChainMoments

open EqualityChainCut (violations)
open WarmEqualityChain (formula link)
open ClauseSpectralThermal (partition weighted euler)
open HotChain (mismatch)
open Polynomial
open scoped Polynomial
open private split_chain from PhysicalPnp.DecoratedLayout

private theorem link_cost (i : Fin n) (x : Fin (n+1)→Bool) :
    violations (link i) x=mismatch (x i.castSucc) (x i.succ) := by
  cases a : x i.castSucc <;> cases b : x i.succ <;>
    simp [violations,link,Std.Sat.CNF.Clause.eval,mismatch,a,b]

private theorem flattened (fs : List (LocalReferenceSpin.Formula n)) (x : Fin n→Bool) :
    violations fs.flatten x=(fs.map (violations · x)).sum := by
  induction fs with
  | nil => rfl
  | cons a b ih => simpa [violations,List.filter_append] using congrArg (List.length (a.filter (fun c => !c.eval x))+·) ih

theorem chain_energy (n : ℕ) (b : Bool) (x : Fin (n+1)→Bool) :
    violations (formula n b) x=HotChain.energy (n+1) true b x := by
  rw [split_chain]
  have body : violations (LocalCNF.each (fun i : Fin n => link i)) x=
      ∑ i : Fin n,mismatch (x i.castSucc) (x i.succ) := by
    simp [LocalCNF.each,flattened,List.map_ofFn,List.sum_ofFn,Function.comp_def,link_cost]
  change violations ([[(0,true)],[(Fin.last n,b)]] ++ _) x = _
  have append (a c : LocalReferenceSpin.Formula (n+1)) :
      violations (a++c) x=violations a x+violations c x := by simp [violations,List.filter_append]
  rw [append,body]
  cases l : x 0 <;> cases r : x (Fin.last n) <;> cases b <;>
    simp [violations,Std.Sat.CNF.Clause.eval,mismatch,l,r,Nat.add_comm] <;> omega

theorem chain_partition (n : ℕ) (b : Bool) :
    partition (formula n b) []=HotChain.partition (n+1) true b X := by
  simp [partition,weighted,ClauseViolationMoments.Extends,chain_energy,HotChain.partition]

theorem difference (n : ℕ) : partition (formula n true) []-partition (formula n false) [] =
    (1-X)^(n+2) := by
  rw [chain_partition,chain_partition,←FixedBathWire.partition_flip (n+1) true true]
  exact HotChain.gap (n+1) X

private theorem euler_sub (p q : ℚ[X]) (k : ℕ) :
    euler^[k] (p-q) = euler^[k] p - euler^[k] q := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply',ih,euler,map_sub,mul_sub]

private theorem multiplicity (r : ℚ[X]) (k j : ℕ) :
    r^(j-k) ∣ euler^[k] (r^j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',euler,Nat.sub_succ']
    exact dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd ih) _

theorem equal_moments (n k : ℕ) (low : k≤n+1) :
    ClauseSpectralSearch.raw (formula n true) [] k=ClauseSpectralSearch.raw (formula n false) [] k := by
  rw [←ClauseSpectralThermal.read,←ClauseSpectralThermal.read,←sub_eq_zero,←eval_sub,←euler_sub,difference]
  have divides : (1-X : ℚ[X]) ∣ euler^[k] ((1-X)^(n+2)) :=
    (dvd_pow_self _ (by omega : n+2-k≠0)).trans (multiplicity _ k _)
  obtain ⟨p,hp⟩ := divides
  simp [hp]

private noncomputable def residual (j : ℕ) (p : ℚ[X]) :=
  X*((1-X)*derivative p-C ((j:ℚ)+1)*p)

private theorem step_factor (j : ℕ) (p : ℚ[X]) :
    euler ((1-X)^(j+1)*p)=(1-X)^j*residual j p := by
  rw [euler,derivative_mul,derivative_pow_succ,derivative_sub,derivative_one,derivative_X,
    pow_succ,residual]
  ring

private theorem leading (k r : ℕ) (p : ℚ[X]) : ∃ q : ℚ[X],
    euler^[k] ((1-X)^(r+k)*p)=(1-X)^r*q ∧
    q.eval 1=(-1:ℚ)^k*(∏ j ∈ Finset.range k, ((r+j+1:ℕ):ℚ))*p.eval 1 := by
  induction k generalizing p with
  | zero => exact ⟨p,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨q,e,v⟩ := ih (residual (r+k) p)
    refine ⟨q,?_,?_⟩
    · rw [Function.iterate_succ_apply,Nat.add_succ,step_factor,e]
    · rw [v,Finset.prod_range_succ,pow_succ]
      simp only [residual,eval_mul,eval_sub,eval_one,eval_X,eval_C,sub_self,zero_mul,one_mul,
        zero_sub,Nat.cast_add,Nat.cast_one]
      ring

/-- The first distinguishing raw power moment has order n+2; its signed
gap is the factorial, with alternating sign. -/
theorem first_difference (n : ℕ) : let k := n+2
    ClauseSpectralSearch.raw (formula n true) [] k - ClauseSpectralSearch.raw (formula n false) [] k =
      (-1:ℚ)^k*Nat.factorial k := by
  dsimp only
  rw [←ClauseSpectralThermal.read,←ClauseSpectralThermal.read,←eval_sub,←euler_sub,difference]
  obtain ⟨q,h,v⟩ := leading (n+2) 0 1
  have factor (k : ℕ) : (∏ j ∈ Finset.range k, ((0+j+1:ℕ):ℚ))=(Nat.factorial k:ℚ) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.prod_range_succ,ih,Nat.factorial_succ,Nat.cast_mul]; simp [mul_comm]
  rw [factor] at v
  simpa only [eval_one,mul_one] using
    (show (euler^[n+2] ((1-X)^(n+2))).eval 1=q.eval 1 by simpa using congrArg (eval 1) h).trans v

theorem reader (n : ℕ) (read : (Fin (n+2)→ℚ) → Bool) :
    ¬∀ b, read (fun i => ClauseSpectralSearch.raw (formula n b) [] i.val)=b := by
  intro correct
  have observations : (fun i : Fin (n+2) => ClauseSpectralSearch.raw (formula n true) [] i.val)=
      fun i => ClauseSpectralSearch.raw (formula n false) [] i.val :=
    funext fun i => equal_moments n _ (by omega)
  exact Bool.noConfusion ((correct true).symm.trans ((congrArg read observations).trans (correct false)))

theorem eight (n : ℕ) (b : Bool) :
    (EqualityChainNative.machine.run (EqualityChainNative.machine.initial (EqualityChainCut.raw n b) []) 8).control=.halt b := by
  rw [EqualityChainNative.eight,EqualityChainNative.answer]

end PhysicalPnp.EqualityChainMoments
