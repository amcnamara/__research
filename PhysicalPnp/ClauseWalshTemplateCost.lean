import PhysicalPnp.ClauseWalshTemplate
import PhysicalPnp.ClauseWalshCost

/-! Executable work accounting for the fixed template compiler. The meter
charges list visits and record construction, unit operations on integer
coefficients, and comparisons or insertions on supports of at most three
addresses. The public geometry is constructed as well as filled. -/

namespace PhysicalPnp.ClauseWalshTemplate

open LocalReferenceSpin (Formula)
open ClauseEnergyPolynomial (Meter)
open ClauseWalsh (Terms rawAt coeff)
open private weigh weigh_spec from PhysicalPnp.ClauseEnergyPolynomialCost
open private constant_flatMap from PhysicalPnp.ClauseWalshTemplate

private def makeCandidates (n : ℕ) : ℕ→Meter (List (Finset (Fin n)))
  | 0 => ⟨[∅],1⟩
  | d+1 =>
    let old := makeCandidates n d
    ⟨∅::(List.finRange n).flatMap (fun i=>old.value.map (insert i)),
      old.work+2+n*(3+4*old.value.length)⟩

private theorem make_value (n d : ℕ) : (makeCandidates n d).value=candidates n d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [makeCandidates,candidates,ih]

private theorem make_work (n : ℕ) : (makeCandidates n 3).work≤7*(n+1)^3 := by
  have step (d : ℕ) : (makeCandidates n (d+1)).work=
      (makeCandidates n d).work+2+n*(3+4*(candidates n d).length) := by simp [makeCandidates,make_value]
  have size (d : ℕ) : (candidates n (d+1)).length=1+n*(candidates n d).length := by
    simp only [candidates,List.length_cons]
    rw [constant_flatMap _ _ (candidates n d).length (fun i=>List.length_map ..),List.length_finRange]
    omega
  rw [step,step,step,size,size,size 0]
  change 1+2+n*(3+4*1)+2+n*(3+4*(1+n*1))+2+n*(3+4*(1+n*(1+n*1)))≤_
  nlinarith [Nat.zero_le (n*n),Nat.zero_le (n*n*n)]

private def member (a : α) [DecidableEq α] : List α→Meter Bool
  | [] => ⟨false,0⟩
  | x::xs =>
    if a=x then ⟨true,1⟩ else
      let tail := member a xs
      ⟨tail.value,tail.work+1⟩

private theorem member_spec [DecidableEq α] (a : α) (xs : List α) :
    ((member a xs).value=true ↔ a∈xs) ∧ (member a xs).work≤xs.length := by
  induction xs with
  | nil => simp [member]
  | cons x xs ih =>
    by_cases eq : a=x <;> simp [member,eq,ih.1,ih.2]

private def unique [DecidableEq α] : List α→Meter (List α)
  | [] => ⟨[],1⟩
  | x::xs =>
    let rest := unique xs
    let hit := member x xs
    ⟨if hit.value then rest.value else x::rest.value,rest.work+hit.work+2⟩

private theorem unique_value [DecidableEq α] (xs : List α) : (unique xs).value=xs.dedup := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hit : x∈xs
    · simp [unique,((member_spec x xs).1.mpr hit),ih,List.dedup_cons_of_mem hit]
    · have miss := Bool.eq_false_iff.mpr (fun h=>hit ((member_spec x xs).1.mp h))
      simp [unique,miss,ih,List.dedup_cons_of_not_mem hit]

private theorem unique_work [DecidableEq α] (xs : List α) : (unique xs).work≤(xs.length+1)^2 := by
  induction xs with
  | nil => simp [unique]
  | cons x xs ih =>
    have probe := (member_spec x xs).2
    change (unique xs).work+(member x xs).work+2≤(xs.length+1+1)^2
    nlinarith only [ih,probe,Nat.zero_le xs.length]

private def fill (source : Terms n) : List (Finset (Fin n))→Meter (Terms n)
  | [] => ⟨[],1⟩
  | s::xs =>
    let v := weigh s source
    let tail := fill source xs
    ⟨(s,v.value)::tail.value,tail.work+v.work+2⟩

private theorem fill_value (source : Terms n) (xs : List (Finset (Fin n))) :
    (fill source xs).value=xs.map (fun s=>(s,coeff source s)) := by
  induction xs with
  | nil => rfl
  | cons s xs ih => simp [fill,ih,(weigh_spec s source).1]

private theorem fill_work (source : Terms n) (xs : List (Finset (Fin n))) :
    (fill source xs).work=1+xs.length*(2*source.length+2) := by
  induction xs with
  | nil => simp [fill]
  | cons s xs ih => simp [fill,ih,(weigh_spec s source).2,Nat.succ_mul]; omega

/-- Build the fixed geometry and expand the input once. Charge one support
comparison and one integer addition per raw record per physical slot. -/
def compileMeter (F : Formula n) : Meter (Terms n) :=
  let names := makeCandidates n 3
  let bank := unique names.value
  let source := ClauseWalsh.rawMeter 3 F
  let result := fill source.value bank.value
  ⟨result.value,names.work+bank.work+source.work+result.work⟩

theorem compile_value (F : Formula n) : (compileMeter F).value=records F := by
  simp [compileMeter,make_value,unique_value,ClauseWalsh.raw_value,fill_value,records,slots]

def workBound (n m : ℕ) :=
  let c := (n+1)^3
  7*c+(c+1)^2+(1+84*m)+(1+c*(16*m+2))

theorem compile_work (F : Formula n) (narrow : ∀ c∈F,c.length≤3) :
    (compileMeter F).work≤workBound n F.length := by
  let c := (n+1)^3
  have emitted : (candidates n 3).length≤c := by
    rw [candidate_count]
    dsimp [c]
    nlinarith [Nat.zero_le (n*n)]
  have banks := (unique_work (candidates n 3)).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right emitted 1) 2)
  have expansion : (ClauseWalsh.rawMeter 3 F).work≤1+84*F.length := by
    simpa only [show 2*3+9*2^3+6=84 by decide,Nat.mul_comm 84] using ClauseWalsh.raw_work 3 F narrow
  have rawSize : (rawAt 3 F).length≤8*F.length := by
    simpa only [show 2^3=8 by decide,Nat.mul_comm 8] using ClauseWalsh.raw_size F 3 narrow 3
  have step : 2*(rawAt 3 F).length+2≤16*F.length+2 := by omega
  have settle := Nat.mul_le_mul (slots_bound n) step
  simp only [compileMeter,make_value,ClauseWalsh.raw_value,unique_value,fill_work]
  change (makeCandidates n 3).work+(unique (candidates n 3)).work+
    (ClauseWalsh.rawMeter 3 F).work+(1+(slots n).length*(2*(rawAt 3 F).length+2))≤_
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (make_work n) banks) expansion)
    (Nat.add_le_add_left settle 1)

end PhysicalPnp.ClauseWalshTemplate
