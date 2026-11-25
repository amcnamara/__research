import PhysicalPnp.WiringNineReader

/-! A partial SAT checker distinct from the one-trial phase measurement.
It validates a full Boolean assignment or certifies that every residue
assignment has the same nonzero mismatch. -/
namespace PhysicalPnp.WiringNineReader
open Std.Sat
open SharingCircle (Triple Site Order)
open WiringNinePhase (weight selected)
open WiringCrossingDefect (Lane lane)
open WiringCrossingDefect.Reader (Station mounted parse station formula_eq)

def impulse [DecidableEq V] (v u : V) : ZMod 9 := if u=v then 1 else 0

def testColumns [DecidableEq V] (ts : List (Triple V)) : Bool :=
  let base := phase ts (fun _=>0)
  decide (base≠0) && (ts.flatMap Triple.sites).all (fun v=>decide (phase ts (impulse v)=base))

private theorem sum_zip (ts : List α) (f : ℕ→α→ZMod 9) :
    (ts.zipIdx.map (fun (t,i)=>f i t)).sum = ∑ i : Fin ts.length,f i.val (ts.get i) := by
  have eq : ts.zipIdx=List.ofFn (fun i : Fin ts.length=>(ts.get i,i.val)) := by
    apply List.ext_getElem <;> simp [List.getElem_zipIdx,List.get_eq_getElem]
  rw [eq,List.map_ofFn,List.sum_ofFn];rfl

private theorem phase_fin (ts : List (Triple V)) (x : V→ZMod 9) :
    phase ts x=∑i : Fin ts.length,weight (i.val : Lane)*(1-sumAt x (ts.get i)) :=
  sum_zip ts (fun i t=>weight (i : Lane)*(1-sumAt x t))

private def linear (ts : List (Triple V)) (x : V→ZMod 9) :=
  ∑ i : Fin ts.length,weight (i.val : Lane)*sumAt x (ts.get i)

private theorem phase_linear (ts : List (Triple V)) (x : V→ZMod 9) :
    phase ts x=phase ts (fun _=>0)-linear ts x := by
  unfold linear
  simp only [phase_fin,mul_sub,mul_one,sumAt,zero_add,sub_zero,Finset.sum_sub_distrib]

private theorem expand [DecidableEq V] (ts : List (Triple V)) (x : V→ZMod 9) :
    linear ts x=∑v∈(ts.flatMap Triple.sites).toFinset,linear ts (impulse v)*x v := by
  classical
  let U := (ts.flatMap Triple.sites).toFinset
  have lookup (v : V) (hv : v∈U) : (∑j∈U,impulse j v*x j)=x v := by simp [impulse,hv,eq_comm]
  change _=∑ v∈U,_
  unfold linear
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let t := ts.get i
  have has (v : V) (h : v∈t.sites) : v∈U := List.mem_toFinset.mpr
    (List.mem_flatMap.mpr ⟨_,List.get_mem ts i,h⟩)
  change _=∑v∈U,weight (i.val : Lane)*sumAt (impulse v) t*x v
  simp only [mul_assoc,←Finset.mul_sum,sumAt,add_mul,Finset.sum_add_distrib]
  rw [lookup _ (has _ (by simp [Triple.sites])),lookup _ (has _ (by simp [Triple.sites])),
      lookup _ (has _ (by simp [Triple.sites]))]

theorem columns_sound [DecidableEq V] (ts : List (Triple V)) (certificate : testColumns ts=true)
    (x : V→ZMod 9) : phase ts x≠0 := by
  simp only [testColumns,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at certificate
  have each (v : V) (h : v∈(ts.flatMap Triple.sites).toFinset) : linear ts (impulse v)=0 := by
    have z := certificate.2 v (List.mem_toFinset.mp h)
    rwa [phase_linear,sub_eq_self] at z
  have zero : linear ts x=0 := by
    rw [expand];exact Finset.sum_eq_zero (fun v h=>by rw [each v h,zero_mul])
  rw [phase_linear,zero,sub_zero]
  exact certificate.1

private theorem holds (ss : List (Station V)) (a : V→Bool) (yes : (mounted ss).eval a=true) :
    ∀s∈ss,s.window.Holds a ∧ s.dataRow.Holds a ∧ s.copyRow.Holds a := by
  change ((ss.flatMap Station.rows).all (CNF.Clause.eval a))=true at yes
  rw [List.all_flatMap,List.all_eq_true] at yes
  intro s member
  have eq : s.rows.eval a=true := yes s member
  simpa [Station.rows,CNF.eval_append,Triple.checked,and_assoc] using eq

theorem head_same [DecidableEq V] (ss : List (Station V)) (a : V→Bool)
    (yes : (mounted ss).eval a=true) (v : V) : a (head ss v)=a v := by
  cases pick : ss.find? (coupled v) with
  | none => simp [head,pick]
  | some s =>
    have hit := List.find?_some pick
    obtain ⟨tag,hb,hc⟩ : s.copyRow.a=v ∧ s.copyRow.b=s.dataRow.b ∧ s.copyRow.c=s.dataRow.c := by
      simpa [coupled] using hit
    obtain ⟨_,hd,ht⟩ := holds ss a yes s (List.mem_of_find?_eq_some pick)
    simp only [Triple.Holds,tag,hb,hc] at hd ht
    simp only [head,pick,Option.map_some,Option.getD_some]
    cases ha : a s.dataRow.a <;> cases hv : a v <;> simp_all [Bool.toNat] <;> omega

theorem phase_at_model [DecidableEq V] (ss : List (Station V)) (a : V→Bool)
    (yes : (mounted ss).eval a=true) : phase (windows ss) (fun v=>(a v).toNat)=0 := by
  rw [phase_fin]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨s,mem,eq⟩ := List.mem_map.mp (List.get_mem (windows ss) i)
  rw [←eq]
  have row := (holds ss a yes s mem).1
  simp only [sumAt,head_same ss a yes]
  have one := congrArg (fun v : ℕ=>(v:ZMod 9)) row
  simp only [Triple.Holds,Nat.cast_add,Nat.cast_one] at one
  rw [one,sub_self,mul_zero]

def decideFormula [DecidableEq V] (F : CNF V) : Option Bool := do
  let ss ← parse F
  let proposed := names ss
  if F.eval proposed.contains then some true
  else if testColumns (windows ss) then some false else none

def verdict (w : Word) : Option Bool := (HistoryCNF.parse w).bind decideFormula

theorem decide_sound [DecidableEq V] {F : CNF V} {b : Bool} (h : decideFormula F=some b) :
    (∃ a,F.eval a=true) ↔ b=true := by
  cases parsed : parse F with
  | none => simp [decideFormula,parsed] at h
  | some ss =>
    simp only [decideFormula,parsed,Bind.bind,Option.bind] at h
    split at h
    next yes => cases h;exact ⟨fun _=>rfl,fun _=>⟨_,yes⟩⟩
    next _ =>
      split at h
      next cert =>
        cases h
        simp only [Bool.false_eq_true,iff_false]
        rintro ⟨a,yes⟩
        rw [←WiringCrossingDefect.Reader.parse_sound F ss parsed] at yes
        exact columns_sound _ cert _ (phase_at_model ss a yes)
      next _ => contradiction

theorem verdict_sound {w : Word} {b : Bool} (h : verdict w=some b) : HistoryCNF.BinarySAT w ↔ b=true := by
  obtain ⟨F,parsed,hit⟩ := Option.bind_eq_some_iff.mp h
  simpa [HistoryCNF.BinarySAT,parsed] using decide_sound hit

theorem all_phases [DecidableEq V] (p : Order (m*6)) (f : Site (m*6) ↪ V) (x : V→ZMod 9) :
    phase (windows (List.ofFn (station (SharingCircle.rot _) p f))) x =
      WiringNinePhase.mismatch p (fun i=>x (f (SharingCircle.data i))) := by
  rw [windows_tab,phase_tab];rfl

theorem decide_named [DecidableEq V] (down : Order m) (mask : Fin m→Bool) (outside : ¬ 3∣m)
    (f : Site (m*6) ↪ V) (b : Bool) :
    decideFormula ((SharingCircle.formula (SharingCircle.rot _) (WiringNinePhase.wires down mask b)).relabel f)=some b := by
  let e := SharingCircle.rot (m*6)
  let p := WiringNinePhase.wires down mask b
  let F := (SharingCircle.formula e p).relabel f
  let ss := List.ofFn (station e p f)
  have fmt : F=mounted ss := formula_eq e p f
  have parsed : parse F=some ss := fmt ▸ WiringCrossingDefect.Reader.parse_mounted ss
  change decideFormula F=_
  simp only [decideFormula,parsed,Bind.bind,Option.bind]
  cases b with
  | true =>
    have yes : F.eval (names ss).contains=true := by
      change ((SharingCircle.formula e p).relabel f).eval _=true
      rw [CNF.eval_relabel,SharingCircle.eval_iff]
      convert SharingCircle.checks_lift _ (WiringNinePhase.positive down mask) using 1
      exact funext (name_on e p f)
    simp [yes]
  | false =>
    have nonzero : 3*(m:ZMod 9)≠0 := by
      intro h
      have z : ((3*m : ℕ):ZMod 9)=0 := by simpa using h
      have div := (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp z
      omega
    have const (x : V→ZMod 9) : phase (windows ss) x=3*(m:ZMod 9) :=
      (all_phases p f x).trans (WiringNinePhase.negative_residue ..)
    have cert : testColumns (windows ss)=true := by simp [testColumns,const,nonzero]
    have miss : ¬F.eval (names ss).contains=true := by
      intro sat
      exact columns_sound _ cert _ (phase_at_model ss _ (fmt ▸ sat))
    simp [miss,cert]

theorem verdict_named (down : Order m) (mask : Fin m→Bool) (outside : ¬ 3∣m) (f : Site (m*6) ↪ ℕ)
    (b : Bool) (w : Word) (parsed : HistoryCNF.parse w=some
      ((SharingCircle.formula (SharingCircle.rot _) (WiringNinePhase.wires down mask b)).relabel f)) :
    verdict w=some b := by rw [verdict,parsed];exact decide_named down mask outside f b

theorem verdict_file (j : ℕ) (b : Bool) : verdict (WiringNinePhase.file j b)=some b := by
  apply verdict_named _ _ _ _ _ _ (parsed_file j b)
  have := WiringCrossingDefect.count_residue j
  omega

end PhysicalPnp.WiringNineReader
