import PhysicalPnp.WiringNineReaderDecision
import PhysicalPnp.WiringCrossingDefectReaderWork
import PhysicalPnp.WiringCrossedNamesWork

/-! Original-word preparation cost with public station order and arbitrary
numeric names. A register operation, an indexed identifier comparison or
a fixed-modulus operation costs one unit. The raw framed parser uses its
own existing index-word ledger. Private-pair and valuation lookups below
measure their visited records. -/
namespace PhysicalPnp.WiringNineReader.Work
open Std.Sat
open ClauseEnergyPolynomial (Meter)
open SharingCircle (Triple)
open WiringCrossingDefect.Reader (Station mounted parse unpack stations)
open WiringCrossedNames.Work (first first_value first_work)
open private equalFormula equalFormula_value equalFormula_work occurrences from PhysicalPnp.WiringCrossingDefectReaderWork

private def mapM (f : α→Meter β) : List α→Meter (List β)
  | [] => ⟨[],1⟩
  | x::xs => let p := f x;let t := mapM f xs;⟨p.value::t.value,p.work+t.work+3⟩

private theorem map_value (f : α→Meter β) (xs : List α) : (mapM f xs).value=xs.map (fun x=>(f x).value) := by
  induction xs with | nil=>rfl | cons x xs ih=>simp [mapM,ih]

private theorem map_work (f : α→Meter β) (xs : List α) (k : ℕ) (hk : ∀x,(f x).work≤k) :
    (mapM f xs).work≤(k+3)*xs.length+1 := by
  induction xs with
  | nil => simp [mapM]
  | cons x xs ih => have := hk x;simp only [mapM,List.length_cons,Nat.mul_add];omega

private def row (ss : List (Station ℕ)) (s : Station ℕ) : Meter (Triple ℕ) :=
  let p := first (coupled s.window.c) ss
  ⟨⟨s.window.a,s.window.b,(p.value.map (fun t=>t.dataRow.a)).getD s.window.c⟩,8*p.work+6⟩

def reduction (ss : List (Station ℕ)) := mapM (row ss) ss

theorem reduction_value (ss : List (Station ℕ)) : (reduction ss).value=windows ss := by
  simp [reduction,map_value,row,windows,head,first_value]

theorem reduction_work (ss : List (Station ℕ)) : (reduction ss).work≤(8*ss.length+9)*ss.length+1 := by
  apply map_work _ _ (8*ss.length+6)
  intro s
  have := first_work (coupled s.window.c) ss
  dsimp [row];omega

private def member (xs : List ℕ) (v : ℕ) : Meter (ZMod 9) :=
  let p := first (fun k=>k==v) xs
  ⟨p.value.isSome.toNat,3*p.work+3⟩

private theorem member_value (xs : List ℕ) (v : ℕ) :
    (member xs v).value=((xs.contains v).toNat:ZMod 9) := by
  simp only [member,first_value]
  have hit : (xs.find? (fun k=>k==v)).isSome=true ↔ v∈xs := by simp
  rw [show (xs.find? (fun k=>k==v)).isSome=xs.contains v from Bool.eq_iff_iff.mpr
    (hit.trans (List.contains_iff_mem).symm)]

private theorem member_work (xs : List ℕ) (v : ℕ) : (member xs v).work≤3*xs.length+3 := by
  have := first_work (fun k=>k==v) xs
  dsimp [member];omega

private def foldPhase (x : ℕ→Meter (ZMod 9)) : List (Triple ℕ×ℕ)→Meter (ZMod 9)
  | [] => ⟨0,1⟩
  | (s,i)::rows =>
    let a := x s.a;let b := x s.b;let c := x s.c;let rest := foldPhase x rows
    ⟨WiringNinePhase.weight (i : WiringCrossingDefect.Lane)*(1-(a.value+b.value+c.value))+rest.value,
      a.work+b.work+c.work+rest.work+16⟩

private theorem fold_value (x : ℕ→Meter (ZMod 9)) (ts : List (Triple ℕ×ℕ)) :
    (foldPhase x ts).value=(ts.map (fun (s,i)=>
      WiringNinePhase.weight (i : WiringCrossingDefect.Lane)*(1-sumAt (fun v=>(x v).value) s))).sum := by
  induction ts with | nil=>rfl | cons h ts ih=>rcases h with ⟨s,i⟩;simp [foldPhase,sumAt,ih]

private theorem fold_work (x : ℕ→Meter (ZMod 9)) (ts : List (Triple ℕ×ℕ)) (k : ℕ) (hk : ∀v,(x v).work≤k) :
    (foldPhase x ts).work≤(3*k+16)*ts.length+1 := by
  induction ts with
  | nil => simp [foldPhase]
  | cons h ts ih =>
    rcases h with ⟨s,i⟩
    have := hk s.a;have := hk s.b;have := hk s.c
    simp only [foldPhase,List.length_cons,Nat.mul_add];omega

private theorem name_count (ss : List (Station ℕ)) : (names ss).length≤2*ss.length := by
  have lim (xs : List (Station ℕ×ℕ)) : (xs.flatMap (fun p=>choices p.1 p.2)).length≤2*xs.length := by
    induction xs with
    | nil => rfl
    | cons h xs ih =>
      rcases h with ⟨s,i⟩
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_add]
      have short : (choices s i).length≤2 := by unfold choices;split <;> simp
      omega
  convert lim ss.zipIdx using 1;simp [names]

/-- Materialize the candidate-name list and collapsed windows once. -/
def preparation (ss : List (Station ℕ)) : Meter (ZMod 9) :=
  let rs := reduction ss
  let ps := names ss
  let answer := foldPhase (member ps) rs.value.zipIdx
  ⟨answer.value,rs.work+answer.work+20*ss.length+4⟩

theorem preparation_value (ss : List (Station ℕ)) : (preparation ss).value=prepare ss := by
  simp [preparation,prepare,reduction_value,fold_value,member_value,phase]

theorem preparation_work (ss : List (Station ℕ)) : (preparation ss).work≤26*ss.length^2+54*ss.length+6 := by
  have red := reduction_work ss
  have n := name_count ss
  have f := fold_work (member (names ss)) (reduction ss).value.zipIdx _ (member_work (names ss))
  have len : (reduction ss).value.zipIdx.length=ss.length := by simp [reduction_value,windows]
  rw [len] at f
  dsimp only [preparation]
  nlinarith [Nat.mul_le_mul_right ss.length n]

private theorem unpack_le (F : CNF ℕ) : (unpack F).length≤F.length := by
  fun_induction unpack F <;> simp_all [unpack];omega

private theorem stations_le (ts : List (Triple ℕ)) : (stations ts).length≤ts.length := by
  fun_induction stations ts <;> simp_all [stations];omega

/-- Each proposed station has twelve clause records and 27 occurrences.
The linear charge covers grammar scanning, building its comparison packet
and walking the clause and literal spines in the equality check. -/
def group (F : CNF ℕ) : Meter (Option (List (Station ℕ))) :=
  let ss := stations (unpack F)
  let yes := equalFormula (mounted ss) F
  ⟨if yes.value then some ss else none,yes.work+100*(F.length+1)+2*occurrences F⟩

theorem group_value (F : CNF ℕ) : (group F).value=parse F := by simp [group,parse,equalFormula_value]

private def rawCore (w : Word) : Meter (Option (ZMod 9)) :=
  let parsed := ClauseLocalBlocks.parseNames w
  match parsed.value with
  | none => ⟨none,parsed.work+1⟩
  | some F =>
    let decoded := group F
    match decoded.value with
    | none => ⟨none,parsed.work+decoded.work+2⟩
    | some ss => let r := preparation ss;⟨some r.value,parsed.work+decoded.work+r.work+3⟩

def raw := rawCore

theorem raw_value (w : Word) : (raw w).value=port_code w := by
  simp only [raw,rawCore,port_code,ClauseLocalBlocks.parseNames_value,group_value]
  cases HistoryCNF.parse w with
  | none => rfl
  | some F => cases p : parse F <;> simp [p,preparation_value]

private theorem input_bounds (w : Word) (F : CNF ℕ) (parsed : HistoryCNF.parse w=some F) :
    occurrences F≤w.length ∧ F.length≤w.length := by
  have packed : SpectralRawFormula.parse w=some (SpectralRawFormula.pack F) := by simp [SpectralRawFormula.parse,parsed]
  have lengths := (SpectralRawFormula.parse_budget _ _ packed).2
  rw [SpectralRawFormula.clause_shape,show (SpectralRawFormula.pack F).formula.length=F.length by simp [SpectralRawFormula.pack]] at lengths
  dsimp [occurrences];omega

theorem raw_work (w : Word) : (raw w).work≤210*(w.length+1)^3 := by
  have parser := ClauseLocalBlocks.parseNames_work w
  have cub := Nat.zero_le (w.length^3)
  simp only [raw,rawCore,ClauseLocalBlocks.parseNames_value,group_value]
  cases p : HistoryCNF.parse w with
  | none => dsimp only;have pos : 0<(w.length+1)^3 := by positivity
            omega
  | some F =>
    obtain ⟨occ,len⟩ := input_bounds w F p
    have shape := equalFormula_work (mounted (stations (unpack F))) F
    have checked : (group F).work≤103*w.length+100 := by dsimp only [group];omega
    cases h : parse F with
    | none => simp only [h];nlinarith
    | some ss =>
      have got : ss=stations (unpack F) := by
        unfold parse at h
        dsimp only at h
        split at h <;> simp_all
      have lim : ss.length≤w.length := got ▸ (stations_le (unpack F)).trans ((unpack_le F).trans len)
      have f := preparation_work ss
      have sq := Nat.pow_le_pow_left lim 2
      simp only [h]
      nlinarith

open private allM all_value all_work sum_le from PhysicalPnp.WiringCrossingDefectReaderWork

def columns (ts : List (Triple ℕ)) : Meter Bool :=
  let rs := ts.zipIdx
  let base := foldPhase (fun _=>⟨0,1⟩) rs
  if base.value=0 then ⟨false,base.work+3*ts.length+3⟩ else
    let checked := allM (fun v=>
      let col := foldPhase (fun u=>⟨impulse v u,2⟩) rs
      ⟨decide (col.value=base.value),col.work+5⟩) (ts.flatMap Triple.sites)
    ⟨checked.value,base.work+checked.work+12*ts.length+4⟩

theorem columns_value (ts : List (Triple ℕ)) : (columns ts).value=testColumns ts := by
  simp only [columns,fold_value,testColumns,phase]
  split <;> simp_all [all_value,fold_value]

theorem columns_work (ts : List (Triple ℕ)) : (columns ts).work≤66*ts.length^2+49*ts.length+5 := by
  let rs := ts.zipIdx
  have init := fold_work (fun _=>⟨0,1⟩) rs 1 (fun _=>le_rfl)
  have firstBound : (foldPhase (fun _=>⟨0,1⟩) rs).work≤19*ts.length+1 := by simpa [rs] using init
  let base := (foldPhase (fun _=>⟨0,1⟩) rs).value
  let one (v : ℕ) : Meter Bool :=
    let p := foldPhase (fun u=>⟨impulse v u,2⟩) rs
    ⟨decide (p.value=base),p.work+5⟩
  have single (v : ℕ) : (one v).work≤22*ts.length+6 := by
    have h := fold_work (fun u=>⟨impulse v u,2⟩) rs 2 (fun _=>le_rfl)
    rw [show rs.length=ts.length from List.length_zipIdx] at h
    change _+5≤_;omega
  have counts (qs : List (Triple ℕ)) : (qs.flatMap Triple.sites).length=3*qs.length := by
    induction qs with
    | nil => rfl
    | cons q qs ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_add,ih,show q.sites.length=3 from rfl];omega
  have trials := (all_work one (ts.flatMap Triple.sites)).trans
    (sum_le _ _ (fun v _=>single v))
  rw [counts] at trials
  unfold columns
  dsimp only
  split
  · change (foldPhase _ rs).work+3*ts.length+3≤_;nlinarith
  · change (foldPhase _ rs).work+(allM one _).work+12*ts.length+4≤_;nlinarith

/-- The all-word partial SAT reader checks its proposed model on the
original clauses, then tries the column certificate only if needed. -/
def decision (w : Word) : Meter (Option Bool) :=
  let p := ClauseLocalBlocks.parseNames w
  match p.value with
  | none => ⟨none,p.work+1⟩
  | some F =>
    let g := group F
    match g.value with
    | none => ⟨none,p.work+g.work+2⟩
    | some ss =>
      let model := WiringCrossingDefect.Reader.Work.candidateReport (names ss) F
      let setup := p.work+g.work+4*model.work+8*(occurrences F+F.length)+20*ss.length+6
      if model.value then ⟨some true,setup⟩ else
        let rs := reduction ss
        let checked := columns rs.value
        ⟨if checked.value then some false else none,setup+rs.work+checked.work+2⟩

theorem decision_value (w : Word) : (decision w).value=verdict w := by
  simp only [decision,verdict,ClauseLocalBlocks.parseNames_value,group_value,
    WiringCrossingDefect.Reader.Work.candidateReport_value,columns_value,reduction_value]
  cases HistoryCNF.parse w with
  | none => rfl
  | some F =>
    cases h : parse F with
    | none => simp [h,decideFormula]
    | some ss => 
      simp only [h,decideFormula,Bind.bind,Option.bind]
      split <;> rfl

theorem decision_work (w : Word) : (decision w).work≤360*(w.length+1)^3 := by
  have p := ClauseLocalBlocks.parseNames_work w
  have cub := Nat.zero_le (w.length^3)
  simp only [decision,ClauseLocalBlocks.parseNames_value,group_value]
  cases h : HistoryCNF.parse w with
  | none =>
    dsimp only
    have pos : 0<(w.length+1)^3 := by positivity
    omega
  | some F =>
    obtain ⟨occ,len⟩ := input_bounds w F h
    have shape := equalFormula_work (mounted (stations (unpack F))) F
    have g : (group F).work≤103*w.length+100 := by dsimp only [group];omega
    cases t : parse F with
    | none => simp only [t];nlinarith
    | some ss =>
      have match_ : ss=stations (unpack F) := by
        unfold parse at t
        dsimp only at t
        split at t <;> simp_all
      have n : ss.length≤w.length := match_ ▸ (stations_le (unpack F)).trans ((unpack_le F).trans len)
      have candidate := WiringCrossingDefect.Reader.Work.candidateReport_work (names ss) F
      have a := candidate.trans (Nat.mul_le_mul occ (show (names ss).length≤2*w.length from
        (name_count ss).trans (Nat.mul_le_mul_left _ n)))
      have r := reduction_work ss
      have c := columns_work (reduction ss).value
      rw [show (reduction ss).value.length=ss.length by simp [reduction_value,windows]] at c
      have sq := Nat.pow_le_pow_left n 2
      simp only [t]
      split <;> dsimp only <;> nlinarith

end PhysicalPnp.WiringNineReader.Work
