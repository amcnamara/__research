import PhysicalPnp.FoldedPulseSturmMidpoints

/-! Sampling only the two outer quarters at every level computes the full
one-sample-per-chamber Sturm index. The addresses depend only on n. Every
query invokes the actual integer pulse circuit on the original clauses. -/
namespace PhysicalPnp.FoldedSAT.Pulse.Sturm

open RobustWitness (Formula)
open QuarterPulse (Assignment child liveCount)

def sites : ℕ→List ℕ
  | 0=>[0]
  | n+1=>
    let previous:=sites n
    previous ++ previous.map (fun i=>4^(n+1)-1-i)

theorem site_count (n : ℕ) : (sites n).length=2^n := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [sites,ih,pow_succ,Nat.mul_two]

theorem sites_inside (n : ℕ) {i : ℕ} (mem : i∈sites n) : i<4^n := by
  induction n generalizing i with
  | zero=>simpa [sites] using mem
  | succ n ih=>
    have grow : 4^n≤(4:ℕ)^(n+1):=by rw [pow_succ];omega
    have positive : 0<(4:ℕ)^(n+1):=by positivity
    change i∈sites n ++ (sites n).map _ at mem
    rcases List.mem_append.mp mem with left|right
    · exact (ih left).trans_le grow
    · obtain ⟨j,_,rfl⟩:=List.mem_map.mp right
      omega

theorem sites_distinct (n : ℕ) : (sites n).Nodup := by
  induction n with
  | zero=>simp [sites]
  | succ n ih=>
    rw [sites,List.nodup_append]
    refine ⟨ih,?_,?_⟩
    · apply List.Nodup.map_on _ ih
      intro a ha b hb eq
      have aInside:=sites_inside n ha
      have bInside:=sites_inside n hb
      rw [pow_succ] at eq
      omega
    · intro i hi same
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp same
      have a:=sites_inside n hi
      have b:=sites_inside n hj
      rw [pow_succ] at a
      omega

private theorem site_hits (n : ℕ) (live : Assignment n→Bool) :
    ((sites n).map fun i=>(hit n live i).toNat).sum=liveCount n live := by
  induction n with
  | zero=>
    rw [QuarterPulse.liveCount_zero]
    cases h:live Fin.elim0 <;> simp [sites,hit,h]
  | succ n ih=>
    rw [sites,List.map_append,List.sum_append,List.map_map,QuarterPulse.liveCount_succ]
    congr 1
    · refine Eq.trans (congrArg List.sum (List.map_congr_left (g:=fun i=>(hit n (child live false) i).toNat) ?_)) (ih _)
      intro i hi
      simp [hit,sites_inside n hi]
    · refine Eq.trans (congrArg List.sum (List.map_congr_left (g:=fun i=>(hit n (child live true) i).toNat) ?_)) (ih _)
      intro i hi
      have inside:=sites_inside n hi
      have low : ¬4^(n+1)-1-i<4^n:=by rw [pow_succ];omega
      have high : 3*4^n≤4^(n+1)-1-i:=by rw [pow_succ];omega
      have reflect_twice : 4^(n+1)-1-(4^(n+1)-1-i)=i:=by rw [pow_succ];omega
      simp [Function.comp_def,hit,low,high,reflect_twice]

def reading (F : Formula n) (i : ℕ) : Bool :=
  decide (0<(Integer.report F (2*(4:ℤ)^n) (2*(i:ℤ)+1)).value)

def skip (F : Formula n) : ℕ := ((sites n).map fun i=>(reading F i).toNat).sum

theorem reading_hit (F : Formula n) {i : ℕ} (inside : i<4^n) :
    reading F i=hit n (F.eval ·) i := by
  rw [reading,peak_numerator F i inside]
  cases h:hit n (F.eval ·) i <;> simp [show 0<(4:ℤ)*4^n by positivity]

theorem skip_exact (F : Formula n) : skip F=(report F (4^n)).changes := by
  rw [midpoints_exact,skip]
  convert (site_hits n (F.eval ·)).trans (QuarterPulse.liveCount_eq_card n _) using 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  rw [reading_hit F (sites_inside n hi)]

def rawSkip (w : Word) := skip (RobustWitness.load w).source

theorem raw_skip_exact (w : Word) : rawSkip w=(raw w (4^(RobustWitness.load w).names)).changes :=
  skip_exact _

end PhysicalPnp.FoldedSAT.Pulse.Sturm
