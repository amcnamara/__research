import PhysicalPnp.ClauseCoverSearchRaw
import PhysicalPnp.ClausePairProbeWork
import PhysicalPnp.ClauseRepairRawWork
import PhysicalPnp.ClausePairBlindRestrictionRaw

/-! Count the exact path taken by the signed cover search. A short-circuiting
list traversal shares the successful call. Branching pays for restriction
and a full vector copy when restoring the chosen sign. All primitive costs
are indexed word and table operations as in the signed binary solver. -/

namespace PhysicalPnp.ClauseCoverSearch

open ClauseEnergyPolynomial (Meter)
open LocalReferenceSpin (Formula)
open private makeRows make_value make_work from PhysicalPnp.ClausePairProbeWork

def firstReport (f : α → Meter (Option β)) : List α → Meter (Option β)
  | [] => ⟨none,1⟩
  | a::as =>
    let head := f a
    match head.value with
    | some v => ⟨some v,head.work+1⟩
    | none =>
      let tail := firstReport f as
      ⟨tail.value,head.work+tail.work+1⟩

theorem first_value (f : α → Meter (Option β)) (xs : List α) :
    (firstReport f xs).value = xs.findSome? (fun x=>(f x).value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : (f x).value <;> simp [firstReport,h,ih]

theorem first_work (f : α → Meter (Option β)) (xs : List α) (M : ℕ) (h : ∀ x ∈ xs,(f x).work≤M) :
    (firstReport f xs).work≤xs.length*(M+1)+1 := by
  induction xs with
  | nil => simp [firstReport]
  | cons x xs ih =>
    have head := h x (by simp)
    have tail := ih (fun y hy=>h y (by simp [hy]))
    cases found : (f x).value <;> simp only [firstReport,found,List.length_cons,Nat.succ_mul] <;> omega

def pivotReport (F : Formula n) := firstReport (fun c=>⟨firstThree c,5⟩) F

theorem pivot_value (F : Formula n) : (pivotReport F).value=pivot F := first_value ..
theorem pivot_work (F : Formula n) : (pivotReport F).work≤F.length*6+1 :=
  first_work _ _ 5 (fun _ _=>by rfl)

theorem choices_count {F : Formula n} {sites : List (Fin n)} (h : pivot F=some sites) :
    (choices sites).length=6 := by
  obtain ⟨c,_,hit⟩ := List.exists_of_findSome?_eq_some h
  rcases c with _|⟨a,c⟩ <;> try contradiction
  rcases c with _|⟨b,c⟩ <;> try contradiction
  rcases c with _|⟨d,c⟩ <;> try contradiction
  cases hit
  rfl

def leafReport : {n : ℕ} → Formula n → Meter (Option (Vector Bool n))
  | 0,F =>
    let check := ClauseRepairRawWork.check (fun _=>false) F
    ⟨if check.value then some #v[] else none,check.work+1⟩
  | _+1,F =>
    let rows := makeRows 0 F
    let solved := GroundReadoutBinarySolver.metered rows.value
    match solved.value with
    | none => ⟨none,rows.work+solved.steps+1⟩
    | some v =>
      let check := ClauseRepairRawWork.check v.get F
      ⟨if check.value then some v else none,rows.work+solved.steps+check.work+2⟩

theorem leaf_value (F : Formula n) : (leafReport F).value=leaf F := by
  cases n with
  | zero => simp [leafReport,leaf,(ClauseRepairRawWork.check_spec F _).1]
  | succ n =>
    cases h : GroundReadoutBinarySolver.solve (F.flatMap (ClausePairProbe.lower 0)) <;>
      simp [leafReport,leaf,make_value,GroundReadoutBinarySolver.metered_solve,h,
        (ClauseRepairRawWork.check_spec F _).1,Option.filter]

def nodeCost (L : ℕ) := 512*(L+1)^3

theorem leaf_work (F : Formula n) (L : ℕ) (names : n≤L) (size : LocalCNF.records F≤L) :
    (leafReport F).work≤nodeCost L := by
  have rows := (LocalCNF.counts_le_records F).1.trans size
  cases n with
  | zero =>
    have bill := (ClauseRepairRawWork.check_spec F (fun _=>false)).2
    simp only [leafReport,nodeCost]
    ring_nf
    omega
  | succ n =>
    let cs := F.flatMap (ClausePairProbe.lower 0)
    have count : cs.length≤2*F.length := by
      have h := ClausePairProbe.system_count F 0 false
      simp only [ClausePairProbe.system,List.length_cons] at h
      dsimp [cs]
      omega
    have solver := GroundReadoutBinarySolver.work_bound cs
    have coarse : GroundReadoutBinarySolver.work cs≤32*(2*L+1)*(L+1)^2+128*(L+1)^3 := by
      apply solver.trans
      gcongr
      omega
    cases result : (GroundReadoutBinarySolver.metered cs).value with
    | none =>
      simp only [leafReport,make_value,show F.flatMap (ClausePairProbe.lower 0)=cs from rfl,result,make_work]
      change 7*F.length+1+GroundReadoutBinarySolver.work cs+1≤nodeCost L
      unfold nodeCost
      ring_nf at coarse ⊢
      omega
    | some v =>
      have check := (ClauseRepairRawWork.check_spec F v.get).2
      simp only [leafReport,make_value,show F.flatMap (ClausePairProbe.lower 0)=cs from rfl,result,make_work]
      change 7*F.length+1+GroundReadoutBinarySolver.work cs+(ClauseRepairRawWork.check v.get F).work+2≤nodeCost L
      unfold nodeCost
      ring_nf at coarse ⊢
      omega

def branch (recurse : Formula n→Meter (Option (Vector Bool n))) (F : Formula n)
    (p : Fin n×Bool) : Meter (Option (Vector Bool n)) :=
  let smaller := ClausePairBlindRestriction.report F p.1 p.2
  let child := recurse smaller.value
  ⟨child.value.map (fun v=>put v p.1 p.2),smaller.work+child.work+n+3⟩

def report : ℕ → Formula n → Meter (Option (Vector Bool n))
  | 0,F => leafReport F
  | k+1,F =>
    let probe := pivotReport F
    match probe.value with
    | none =>
      let solved := leafReport F
      ⟨solved.value,probe.work+solved.work+1⟩
    | some sites =>
      let jobs := firstReport (branch (report k) F) (choices sites)
      ⟨jobs.value,probe.work+jobs.work+20⟩

theorem value (k : ℕ) (F : Formula n) : (report k F).value=run k F := by
  induction k generalizing F with
  | zero => exact leaf_value F
  | succ k ih =>
    cases h : pivot F <;>
      simp [report,run,pivot_value,h,leaf_value,first_value,branch,ClausePairBlindRestriction.report_value,ih]

end PhysicalPnp.ClauseCoverSearch
