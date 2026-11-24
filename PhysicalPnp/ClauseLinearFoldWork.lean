import PhysicalPnp.ClauseLinearFoldSearch
import PhysicalPnp.ClauseCoverSearchMeter

/-! One search pass over the public formula, charging indexed name tests,
list records, and ternary row comparisons. A length check scans its whole
row; a permutation check receives two triples. This meter describes the
source-list algorithm and its bounded-size primitive tests. -/
namespace PhysicalPnp.ClauseLinearFold

open LocalReferenceSpin (Formula)
open ClauseEnergyPolynomial (Meter)
open ClauseCoverSearch (firstReport first_value first_work)

def privateRows (p : Pattern n) : Formula n → Meter (Formula n)
  | [] => ⟨[],1⟩
  | c::cs => let tail:=privateRows p cs
             ⟨if touches p c then c::tail.value else tail.value,tail.work+5*c.length+2⟩

theorem private_rows (p : Pattern n) (F : Formula n) :
    (privateRows p F).value=inside p F ∧ (privateRows p F).work≤5*LocalCNF.records F+1 := by
  induction F with
  | nil => exact ⟨rfl,by simp [privateRows,LocalCNF.records]⟩
  | cons c F ih =>
    refine ⟨by simp only [privateRows,inside,List.filter_cons,ih.1],?_⟩
    change (privateRows p F).work+5*c.length+2≤5*(1+c.length+LocalCNF.records F)+1
    omega

def anyRow (c : Clause n) : Formula n → Meter Bool
  | [] => ⟨false,1⟩
  | d::ds => let cost := c.length+d.length+20
             if sameRow c d then ⟨true,cost⟩ else let tail:=anyRow c ds; ⟨tail.value,tail.work+cost⟩

def allRows (G : Formula n) : Formula n → Meter Bool
  | [] => ⟨true,1⟩
  | c::cs => let head:=anyRow c G
             if head.value then let tail:=allRows G cs; ⟨tail.value,head.work+tail.work+1⟩ else ⟨false,head.work+1⟩

private theorem any_value (c : Clause n) (G : Formula n) : (anyRow c G).value=G.any (sameRow c) := by
  induction G with
  | nil => rfl
  | cons d ds ih => cases h : sameRow c d <;> simp [anyRow,h,ih]

private theorem all_value (F G : Formula n) : (allRows G F).value=represented F G := by
  induction F with
  | nil => rfl
  | cons c cs ih => cases h : (anyRow c G).value <;> simp [allRows,h,represented,←any_value,ih]

private theorem any_work (c : Clause n) (G : Formula n) (M : ℕ) (size : c.length≤M) (width : ∀d∈G,d.length≤M) :
    (anyRow c G).work≤G.length*(2*M+20)+1 := by
  induction G with
  | nil => simp [anyRow]
  | cons d ds ih =>
    have next := width d List.mem_cons_self
    have rest := ih (fun e he=>width e (List.mem_cons_of_mem _ he))
    have step : (d::ds).length*(2*M+20)=ds.length*(2*M+20)+(2*M+20) := Nat.succ_mul _ _
    cases h : sameRow c d <;> simp only [anyRow,h,Bool.false_eq_true,if_false,if_true,step] <;> omega

private theorem all_work (F G : Formula n) (M : ℕ) (left : ∀c∈F,c.length≤M) (right : ∀d∈G,d.length≤M) :
    (allRows G F).work≤F.length*(G.length*(2*M+20)+2)+1 := by
  induction F with
  | nil => simp [allRows]
  | cons c cs ih =>
    have head := any_work c G M (left c List.mem_cons_self) right
    have tail := ih (fun d hd=>left d (List.mem_cons_of_mem _ hd))
    have step : (c::cs).length*(G.length*(2*M+20)+2)=cs.length*(G.length*(2*M+20)+2)+(G.length*(2*M+20)+2) := Nat.succ_mul _ _
    cases h : (anyRow c G).value <;> simp only [allRows,h,Bool.false_eq_true,if_false,if_true,step] <;> omega

def checkReport (F : Formula n) (p : Pattern n) : Meter Bool :=
  let near:=privateRows p F
  let pre:=near.work+near.value.length+64
  if decide (WellFormed p) && near.value.length==6 then
    let a:=allRows near.value (rows p)
    let b:=allRows (rows p) near.value
    ⟨a.value && b.value,pre+a.work+b.work⟩
  else ⟨false,pre⟩

theorem check_value (F : Formula n) (p : Pattern n) : (checkReport F p).value=check F p := by
  cases formed : decide (WellFormed p) <;> cases number : ((inside p F).length==6) <;>
    simp [checkReport,check,(private_rows p F).1,formed,number,all_value]

theorem check_work (F : Formula n) (p : Pattern n) (L : ℕ) (size : LocalCNF.records F≤L) :
    (checkReport F p).work≤4096*(L+1) := by
  obtain ⟨present,scan⟩ := private_rows p F
  have width (c) (hc : c∈inside p F) : c.length≤L+3 := by
    have small := LocalCNF.counts_le_records F
    have within : c.length≤(F.map List.length).sum := List.le_sum_of_mem (List.mem_map_of_mem (List.mem_filter.mp hc).1)
    omega
  have expected (c) (hc : c∈rows p) : c.length≤L+3 := by
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hd
    change 3≤L+3
    omega
  have six : (rows p).length=6 := by simp [rows,ClauseLinearForcer.formula,Std.Sat.CNF.relabel]
  have back := all_work (rows p) (inside p F) (L+3) expected width
  have forward := all_work (inside p F) (rows p) (L+3) width expected
  have near : (inside p F).length≤L := (List.length_filter_le ..).trans ((LocalCNF.counts_le_records F).1.trans size)
  unfold checkReport
  simp only [present]
  split
  · rename_i h
    have len : (inside p F).length=6 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
    rw [len,six] at back forward
    dsimp only
    omega
  · dsimp only
    omega

private def finishReport (F : Formula n) (a c b d : Reading n) : Meter (Option (Pattern n)) :=
  if lastPair a c d then
    let p:=propose a c b d
    let checked:=checkReport F p
    ⟨if checked.value then some p else none,checked.work+3⟩
  else ⟨none,3⟩

private def bReport (F : Formula n) (rs : List (Reading n)) (a c b : Reading n) : Meter (Option (Pattern n)) :=
  if middle a c b then let rest:=firstReport (finishReport F a c b) rs; ⟨rest.value,rest.work+3⟩ else ⟨none,3⟩

private def cReport (F : Formula n) (rs : List (Reading n)) (a c : Reading n) : Meter (Option (Pattern n)) :=
  if a.head==c.head then let rest:=firstReport (bReport F rs a c) rs; ⟨rest.value,rest.work+1⟩ else ⟨none,1⟩

def scanReport (F : Formula n) : Meter (Option (Pattern n)) :=
  let rs:=readings F
  let seeds:=rs.filter seed
  let out:=firstReport (fun a=>firstReport (cReport F rs a) seeds) seeds
  ⟨out.value,out.work+64*(LocalCNF.records F+1)⟩

theorem scan_value (F : Formula n) : (scanReport F).value=discover F := by
  have last_ (a c b d : Reading n) : (finishReport F a c b d).value=finish F a c b d := by
    cases h : lastPair a c d <;> simp [finishReport,finish,h,check_value]
  have mid_ (a c b : Reading n) (rs) : (bReport F rs a c b).value=nextB F rs a c b := by
    cases h : middle a c b <;> simp [bReport,nextB,h,first_value,last_]
  have first_ (a c : Reading n) (rs) : (cReport F rs a c).value=nextC F rs a c := by
    cases h : (a.head==c.head) <;> simp [cReport,nextC,h,first_value,mid_]
  simp [scanReport,discover,first_value,first_]

/-- At most four nested scans of the input's ordered ternary readings. The
arithmetic polynomial charges preparation of those lists once per pass. -/
theorem scan_work (F : Formula n) (L : ℕ) (size : LocalCNF.records F≤L) :
    (scanReport F).work≤6000000*(L+1)^5 := by
  let rs := readings F
  let ss := rs.filter seed
  let R := 6*L
  let stage (c : ℕ) := R*(c+1)+4
  let base := 4096*(L+1)+3
  have rsBound : rs.length≤R := (readings_count F).trans (Nat.mul_le_mul_left 6 ((LocalCNF.counts_le_records F).1.trans size))
  have ssBound : ss.length≤R := (List.length_filter_le ..).trans rsBound
  have last_ (a c b d : Reading n) : (finishReport F a c b d).work≤base := by
    unfold finishReport; split
    · exact Nat.add_le_add_right (check_work F _ L size) _
    · dsimp [base]; omega
  have middle_ (a c b : Reading n) : (bReport F rs a c b).work≤stage base := by
    unfold bReport; split
    · have h := first_work (finishReport F a c b) rs base (fun d _=>last_ ..)
      have scaled := Nat.mul_le_mul_right (base+1) rsBound
      dsimp [stage]; omega
    · dsimp [stage]; omega
  have first_ (a c : Reading n) : (cReport F rs a c).work≤stage (stage base) := by
    unfold cReport; split
    · have h := first_work (bReport F rs a c) rs (stage base) (fun b _=>middle_ ..)
      have scaled := Nat.mul_le_mul_right (stage base+1) rsBound
      dsimp only [stage] at h scaled ⊢; omega
    · dsimp only [stage]; omega
  have over (a : Reading n) : (firstReport (cReport F rs a) ss).work≤stage (stage (stage base)) := by
    have h := first_work (cReport F rs a) ss (stage (stage base)) (fun c _=>first_ ..)
    have scaled := Nat.mul_le_mul_right (stage (stage base)+1) ssBound
    dsimp only [stage] at h scaled ⊢; omega
  have all_ := first_work (fun a=>firstReport (cReport F rs a) ss) ss (stage (stage (stage base))) (fun a _=>over a)
  have scaled := Nat.mul_le_mul_right (stage (stage (stage base))+1) ssBound
  change (firstReport (fun a=>firstReport (cReport F rs a) ss) ss).work+64*(LocalCNF.records F+1)≤_
  apply (Nat.add_le_add all_ (Nat.mul_le_mul_left 64 (Nat.add_le_add_right size 1))).trans
  apply (Nat.add_le_add_right (Nat.add_le_add_right scaled 1) _).trans
  dsimp [stage,R,base]; ring_nf; omega

end PhysicalPnp.ClauseLinearFold
