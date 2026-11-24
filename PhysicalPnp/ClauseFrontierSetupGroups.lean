import PhysicalPnp.ClauseFrontierSetupScopes

/-! Each distinct scope is visited once. Wide scopes incur the width test
alone. The remaining groups read at most eight local truth-table rows. -/
namespace PhysicalPnp.ClauseFrontierSetup

open ClauseEnergyPolynomial (Meter)
open ClauseLocalAffine (Block Equation Closed xor3 affineTest equations)
open ClauseFrontierAffine (Scope known covered constraints)
open ClauseLocalBlocks (Tagged label keys bucket fiber mounted groups literals)
open LocalReferenceSpin (Formula)
open private fiber_literals from PhysicalPnp.ClauseLocalBlocksWork

/-- Closure under ternary XOR is tested directly on the shared local word
list. The charge covers all triples, four table paths, indexed bit access
and word-list construction even when Boolean short circuiting stops early. -/
def closureTest (B : Block n) : Meter Bool :=
  let words := Transmission.assignments B.address.length
  let ok := words.all fun x=>words.all fun y=>words.all fun z=>
    decide (B.table.get x=true → B.table.get y=true → B.table.get z=true →
      B.table.get (xor3 x y z)=true)
  ⟨ok,64*(B.address.length+1)^2*(words.length+1)^3+64⟩

theorem closure_value (B : Block n) : (closureTest B).value=affineTest B.table := by
  apply Bool.eq_iff_iff.mpr
  simp only [closureTest,List.all_eq_true,Transmission.mem_assignments,true_implies,decide_eq_true_eq,
    ClauseLocalAffine.affineTest_iff,Closed]

theorem closure_work (B : Block n) : (closureTest B).work≤750000 := by
  have r := B.small
  have w := (ClauseLocalAffine.local_budget B).1
  change 64*(B.address.length+1)^2*((Transmission.assignments B.address.length).length+1)^3+64≤_
  calc
    _ ≤ 64*(3+1)^2*(8+1)^3+64 := by gcongr
    _ ≤ 750000 := by decide

abbrev Classified (n : ℕ) := List (Equation n) × List (Scope n)

def classify (ts : List (Tagged n)) : List (Scope n)→Meter (Classified n)
  | [] => ⟨([],[]),1⟩
  | s::ss =>
    let later := classify ts ss
    if h : s.card≤3 then
      let cs := takeBucket s ts
      let block := ClauseLocalBlocks.buildMeter s h cs.value
      let eqs := ClauseLocalAffineWork.prepareBlock block.value
      let affine := closureTest block.value
      ⟨(eqs.value++later.value.1,if affine.value then s::later.value.2 else later.value.2),
        later.work+cs.work+block.work+eqs.work+affine.work+s.card+16⟩
    else ⟨later.value,later.work+s.card+2⟩

private theorem classify_spec (ts : List (Tagged n)) (ss : List (Scope n)) :
    (classify ts ss).value=
      (equations (ss.filterMap (mounted ts)),
        ss.filter (fun s=>(mounted ts s).any (fun B=>affineTest B.table))) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    by_cases h:s.card≤3
    · simp only [classify,h,dif_pos,takeBucket_value,ClauseLocalBlocks.build_value,
        ClauseLocalAffineWork.prepareBlock_value,closure_value,ih,List.filterMap_cons,List.filter_cons,mounted,
        Option.any_some,equations,List.flatMap_cons]
    · simp [classify,mounted,h,ih]

theorem classify_value (F : Formula n) :
    (classify (label F) (keys (label F))).value=(constraints F,covered F) := by
  rw [classify_spec]
  apply Prod.ext
  · rfl
  · apply List.filter_congr
    intro s _
    by_cases h:s.card≤3 <;> simp [known,mounted,h,ClauseLocalBlocks.bucket_eq]

def perGroup (n R : ℕ) := (R+1)*(scopeCost n+180)+n+760000

theorem classify_work (F : Formula n) (R : ℕ) (rows : F.length≤R) (bits : literals F≤R)
    (ss : List (Scope n)) :
    (classify (label F) ss).work≤1+ss.length*perGroup n R := by
  induction ss with
  | nil => simp [classify]
  | cons s ss ih =>
    have sc : s.card≤n := by simpa using s.card_le_univ
    have cheap := takeBucket_work s (label F)
    have price := Nat.mul_le_mul_right (scopeCost n) rows
    rw [show (label F).length=F.length from List.length_map ..] at cheap
    have bucketSize : (takeBucket s (label F)).value = fiber F s := by
      rw [takeBucket_value,ClauseLocalBlocks.bucket_eq]
    simp only [classify,List.length_cons,Nat.succ_mul]
    split
    · rename_i h
      let B := (ClauseLocalBlocks.buildMeter s h (takeBucket s (label F)).value).value
      have tb := ClauseLocalBlocks.build_work s h (takeBucket s (label F)).value R
        (bucketSize ▸ (List.length_filter_le ..).trans rows)
        (bucketSize ▸ (fiber_literals F s).trans bits)
      have eqs := ClauseLocalAffineWork.prepareBlock_work B
      have affine := closure_work B
      change (classify (label F) ss).work+(takeBucket s (label F)).work+
          (ClauseLocalBlocks.buildMeter s h (takeBucket s (label F)).value).work+
          (ClauseLocalAffineWork.prepareBlock B).work+(closureTest B).work+s.card+16≤_
      have budget : 1+R*scopeCost n+180*(R+1)+750000+2500+n+16≤perGroup n R := by
        unfold perGroup
        nlinarith only [Nat.zero_le (scopeCost n)]
      omega
    · change (classify (label F) ss).work+s.card+2≤_
      have small : n+2≤perGroup n R := by unfold perGroup; omega
      omega

end PhysicalPnp.ClauseFrontierSetup
