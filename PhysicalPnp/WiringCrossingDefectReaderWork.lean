import PhysicalPnp.WiringCrossingDefectReaderFile
import PhysicalPnp.ClauseLocalBlocksParse
import Mathlib.Tactic.Linarith

/-! Counts of numeric identifier comparisons on the parsed station reader.
Every name probe in the primal assignment, each field column, and the
comparison with the original packet is included. Field operations have
constant modulus three. The original framed parser has its own ledger. -/
namespace PhysicalPnp.WiringCrossingDefect.Reader.Work
open Std.Sat
open ClauseEnergyPolynomial (Meter)

private def allM (p : α→Meter Bool) : List α→Meter Bool
  | [] => ⟨true,0⟩
  | h::t => let v := p h
            if v.value then
              let s := allM p t
              ⟨s.value,v.work+s.work⟩
            else ⟨false,v.work⟩

private theorem all_value (p : α→Meter Bool) (xs : List α) :
    (allM p xs).value=xs.all (fun x=>(p x).value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [allM,List.all_cons];split <;> simp_all

private theorem all_work (p : α→Meter Bool) (xs : List α) :
    (allM p xs).work≤(xs.map (fun x=>(p x).work)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [allM,List.map_cons,List.sum_cons];split <;> (try dsimp only) <;> omega

private def someM (p : α→Meter Bool) (xs : List α) : Meter Bool :=
  let s := allM (fun x=>let v := p x;⟨!v.value,v.work⟩) xs
  ⟨!s.value,s.work⟩

private theorem some_value (p : α→Meter Bool) (xs : List α) :
    (someM p xs).value=xs.any (fun x=>(p x).value) := by
  simp only [someM,all_value]
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : (p x).value <;> simp_all

private theorem some_work (p : α→Meter Bool) (xs : List α) :
    (someM p xs).work≤(xs.map (fun x=>(p x).work)).sum := all_work _ _

private theorem sum_le {f : α→ℕ} (xs : List α) (k : ℕ) (h : ∀x∈xs,f x≤k) :
    (xs.map f).sum≤xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have one := h x (List.mem_cons_self ..)
    have rest := ih (fun z hz=>h z (List.mem_cons_of_mem _ hz))
    simp [Nat.add_mul];omega

private def member (xs : List ℕ) (v : ℕ) := someM (fun u=>⟨decide (u=v),1⟩) xs
private theorem member_value (xs : List ℕ) (v : ℕ) : (member xs v).value=xs.contains v := by
  rw [member,some_value]
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true,List.contains_iff_mem,decide_eq_true_eq]
  exact ⟨fun ⟨i,hi,e⟩=>e ▸ hi,fun h=>⟨v,h,rfl⟩⟩
private theorem member_work (xs : List ℕ) (v : ℕ) : (member xs v).work≤xs.length := by
  simpa using (some_work (fun (u : ℕ)=>⟨decide (u=v),1⟩) xs)

private def candidateRow (xs : List ℕ) (c : CNF.Clause ℕ) :=
  someM (fun l=>let m := member xs l.1;⟨m.value==l.2,m.work⟩) c

private theorem candidateRow_value (xs : List ℕ) (c : CNF.Clause ℕ) :
    (candidateRow xs c).value=c.eval xs.contains := by
  simp [candidateRow,some_value,member_value,CNF.Clause.eval]

private theorem candidateRow_work (xs : List ℕ) (c : CNF.Clause ℕ) :
    (candidateRow xs c).work≤c.length*xs.length := by
  exact (some_work _ _).trans (sum_le _ _ (fun l _=>member_work xs l.1))

private def occurrences (F : CNF ℕ) := (F.map List.length).sum

def candidateReport (xs : List ℕ) (F : CNF ℕ) := allM (candidateRow xs) F

theorem candidateReport_value (xs : List ℕ) (F : CNF ℕ) :
    (candidateReport xs F).value=F.eval xs.contains := by
  simp [candidateReport,all_value,candidateRow_value,CNF.eval]

theorem candidateReport_work (xs : List ℕ) (F : CNF ℕ) :
    (candidateReport xs F).work≤occurrences F*xs.length := by
  apply (all_work _ _).trans
  induction F with
  | nil => simp [occurrences]
  | cons c cs ih =>
    have first := candidateRow_work xs c
    simp only [occurrences,List.map_cons,List.sum_cons,add_mul] at ih ⊢
    omega

/-- Each station evaluates three triples, hence nine equality lookups
for the probed name, including repeated occurrences. -/
private def column (v : ℕ) : List (Station ℕ×ℕ)→Meter (ZMod 3)
  | [] => ⟨0,0⟩
  | (s,i)::rest =>
    let t := column v rest
    let x := spike v
    ⟨(weight i*value x s.window+correction i*value x s.dataRow-correction i*value x s.copyRow)+t.value,9+t.work⟩

private theorem column_value (v : ℕ) (xs : List (Station ℕ×ℕ)) :
    (column v xs).value=(xs.map (fun (s,i)=>weight i*value (spike v) s.window+
      correction i*value (spike v) s.dataRow-correction i*value (spike v) s.copyRow)).sum := by
  induction xs with
  | nil => rfl
  | cons h xs ih => rcases h with ⟨s,i⟩;simp [column,ih]

private theorem column_work (v : ℕ) (xs : List (Station ℕ×ℕ)) : (column v xs).work=9*xs.length := by
  induction xs with
  | nil => rfl
  | cons h xs ih => rcases h with ⟨s,i⟩;simp [column,ih,Nat.mul_add,Nat.add_comm]

private theorem enumerated (ss : List (Station ℕ)) :
    ss.zipIdx=List.ofFn (fun i : Fin ss.length=>(ss.get i,i.val)) := by
  apply List.ext_getElem <;> simp [List.getElem_zipIdx,List.get_eq_getElem]

private theorem column_score (v : ℕ) (ss : List (Station ℕ)) :
    (column v ss.zipIdx).value=score ss (spike v) := by
  rw [column_value,enumerated,List.map_ofFn,List.sum_ofFn]
  rfl

private theorem names_length (ss : List (Station ℕ)) : (ss.flatMap names).length=9*ss.length := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp [names,SharingCircle.Triple.sites,ih,Nat.mul_add,Nat.add_comm];omega

private theorem selected_length (ss : List (Station ℕ)) : (selectedNames ss).length≤2*ss.length := by
  change ((List.ofFn _).flatten).length≤_
  rw [List.length_flatten]
  apply (sum_le _ 2 (fun x hx=>?_)).trans
  · simp [Nat.mul_comm]
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    split <;> simp

def obstructionReport (ss : List (Station ℕ)) : Meter Bool :=
  let rows := ss.zipIdx
  if rhs ss=0 then ⟨false,0⟩ else
    allM (fun v=>let c := column v rows;⟨decide (c.value=0),c.work⟩) (ss.flatMap names)

theorem obstructionReport_value (ss : List (Station ℕ)) : (obstructionReport ss).value=obstruction ss := by
  simp only [obstructionReport,obstruction,scoreArray_eq]
  split <;> simp_all [all_value,column_score]

theorem obstructionReport_work (ss : List (Station ℕ)) : (obstructionReport ss).work≤81*ss.length^2 := by
  unfold obstructionReport
  split
  · simp
  · apply (all_work _ _).trans
    rw [show 81*ss.length^2=(ss.flatMap names).length*(9*ss.length) by rw [names_length];ring]
    apply sum_le
    intro v _
    simp [column_work]

private def equalRow : CNF.Clause ℕ→CNF.Clause ℕ→Meter Bool
  | [],[] => ⟨true,0⟩
  | (u,b)::xs,(v,c)::ys =>
    if u=v ∧ b=c then let r := equalRow xs ys;⟨r.value,1+r.work⟩ else ⟨false,1⟩
  | _,_ => ⟨false,0⟩

private theorem equalRow_value (c d : CNF.Clause ℕ) : (equalRow c d).value=decide (c=d) := by
  induction c generalizing d with
  | nil => cases d <;> rfl
  | cons h t ih =>
    cases d with
    | nil => cases h;rfl
    | cons h' t' => rcases h with ⟨u,b⟩;rcases h' with ⟨v,c⟩;simp [equalRow,ih,Prod.ext_iff];split <;> simp_all

private theorem equalRow_work (c d : CNF.Clause ℕ) : (equalRow c d).work≤d.length := by
  induction c generalizing d with
  | nil => cases d <;> simp [equalRow]
  | cons h t ih =>
    cases d with
    | nil => cases h;rfl
    | cons h' t' => rcases h with ⟨u,b⟩;rcases h' with ⟨v,c⟩;have := ih t';simp only [equalRow,List.length_cons];split <;> (try dsimp only) <;> omega

private def equalFormula : CNF ℕ→CNF ℕ→Meter Bool
  | [],[] => ⟨true,0⟩
  | c::cs,d::ds =>
    let here := equalRow c d
    if here.value then let r := equalFormula cs ds;⟨r.value,here.work+r.work⟩ else here
  | _,_ => ⟨false,0⟩

private theorem equalFormula_value (F G : CNF ℕ) : (equalFormula F G).value=decide (F=G) := by
  induction F generalizing G with
  | nil => cases G <;> rfl
  | cons c cs ih => cases G with
    | nil => rfl
    | cons d ds => by_cases h : c=d <;> simp [equalFormula,equalRow_value,h,ih]

private theorem equalFormula_work (F G : CNF ℕ) : (equalFormula F G).work≤occurrences G := by
  induction F generalizing G with
  | nil => cases G <;> simp [equalFormula,occurrences]
  | cons c cs ih => cases G with
    | nil => rfl
    | cons d ds =>
      have := equalRow_work c d
      have := ih ds
      simp only [equalFormula,occurrences,List.map_cons,List.sum_cons] at *
      split <;> (try dsimp only) <;> omega

/-- Counts identifier comparisons in the full formula checker. -/
def report (F : CNF ℕ) : Meter (Option Bool) :=
  let ss := stations (unpack F)
  let valid := equalFormula (mounted ss) F
  if valid.value then
    let a := candidateReport (selectedNames ss) F
    if a.value then ⟨some true,valid.work+a.work⟩ else
      let v := obstructionReport ss
      ⟨if v.value then some false else none,valid.work+a.work+v.work⟩
  else ⟨none,valid.work⟩

theorem report_value (F : CNF ℕ) : (report F).value=check F := by
  simp only [report,check,parse,equalFormula_value,candidateReport_value,obstructionReport_value]
  split <;> simp_all
  split <;> simp_all

private theorem mounted_size (ss : List (Station ℕ)) : occurrences (mounted ss)=27*ss.length := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change 3+(2+(2+(2+(3+(2+(2+(2+(3+(2+(2+(2+occurrences (mounted ss))))))))))))=_
    rw [ih,List.length_cons,Nat.mul_add];omega

theorem report_work (F : CNF ℕ) : (report F).work≤occurrences F+135*(F.length)^2 := by
  let ss := stations (unpack F)
  have valBound := equalFormula_work (mounted ss) F
  unfold report
  dsimp only
  split
  next valid =>
    have same : mounted ss=F := by simpa only [ss,equalFormula_value,decide_eq_true_eq] using valid
    have pack : F.length=12*ss.length := by
      rw [←same];induction ss with
      | nil => rfl
      | cons s ss ih =>
        change (s.rows++mounted ss).length=_
        rw [List.length_append,show s.rows.length=12 from rfl,ih,List.length_cons,Nat.mul_add];omega
    have occur : occurrences F=27*ss.length := same ▸ mounted_size ss
    have v := obstructionReport_work ss
    have a := (candidateReport_work (selectedNames ss) F).trans
      (Nat.mul_le_mul_left _ (selected_length ss))
    rw [show stations (unpack F)=ss from rfl]
    have total : (equalFormula (mounted ss) F).work + (candidateReport (selectedNames ss) F).work + (obstructionReport ss).work ≤ occurrences F+135*F.length^2 := by
      rw [occur,pack]
      rw [occur] at a valBound
      nlinarith
    split <;> dsimp only <;> omega
  next invalid => exact valBound.trans (Nat.le_add_right ..)

/-- The original framed parser charges its indexed operations. The remainder
charges numeric identifier comparisons, as in `report`. -/
def raw (w : Word) : Meter (Option Bool) :=
  let p := ClauseLocalBlocks.parseNames w
  match p.value with
  | none => ⟨none,p.work⟩
  | some F => let r := report F;⟨r.value,p.work+r.work⟩

theorem raw_value (w : Word) : (raw w).value=read w := by
  simp only [raw,read,ClauseLocalBlocks.parseNames_value]
  cases HistoryCNF.parse w <;> simp [report_value]

theorem raw_work (w : Word) : (raw w).work≤154*(w.length+1)^3 := by
  have par := ClauseLocalBlocks.parseNames_work w
  simp only [raw,ClauseLocalBlocks.parseNames_value]
  cases parsed : HistoryCNF.parse w with
  | none => dsimp only;nlinarith
  | some F =>
    have packed : SpectralRawFormula.parse w=some (SpectralRawFormula.pack F) := by
      simp [SpectralRawFormula.parse,parsed]
    have lengths := (SpectralRawFormula.parse_budget _ _ packed).2
    rw [SpectralRawFormula.clause_shape] at lengths
    have count : (SpectralRawFormula.pack F).formula.length=F.length := by simp [SpectralRawFormula.pack]
    rw [count] at lengths
    have occ : occurrences F≤w.length := by dsimp [occurrences];omega
    have num : F.length≤w.length := by omega
    have sq := Nat.pow_le_pow_left num 2
    have r := (report_work F).trans (Nat.add_le_add occ (Nat.mul_le_mul_left 135 sq))
    dsimp only
    nlinarith [Nat.zero_le w.length,Nat.zero_le (w.length^2),Nat.zero_le (w.length^3)]

end PhysicalPnp.WiringCrossingDefect.Reader.Work
