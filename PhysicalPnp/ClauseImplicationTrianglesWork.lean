import PhysicalPnp.ClauseImplicationTriangles
import PhysicalPnp.ClauseLocalBlocksPack

/-! Meter the explicit edge-list search. Only the first three list cells
of a clause are needed to recognize an implication. Bounded endpoint
comparisons and list-cell operations use the indexed-record convention. -/
namespace PhysicalPnp.ClauseImplicationTriangles

open ClauseEnergyPolynomial (Meter)
open LocalReferenceSpin (Formula)
open ClauseLocalAffine (Equation)
open SpectralRawFormula (Packed)

private def scan (f : α→Meter Bool) : List α→Meter Bool
  | [] => ⟨false,1⟩
  | x::xs =>
    let test := f x
    if test.value then ⟨true,test.work+1⟩ else
      let rest := scan f xs
      ⟨rest.value,test.work+rest.work+1⟩

private theorem scan_value (f : α→Meter Bool) (xs : List α) :
    (scan f xs).value=xs.any (fun x=>(f x).value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : (f x).value <;> simp [scan,h,ih]

private theorem scan_work (f : α→Meter Bool) (xs : List α) (b : ℕ) (cost : ∀x,(f x).work≤b) :
    (scan f xs).work≤1+xs.length*(b+1) := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    have test := cost x
    cases h : (f x).value <;> simp only [scan,h,Bool.false_eq_true,if_false,if_true,List.length_cons,
      Nat.succ_mul] <;> omega

private def load : Formula n→Meter (List (Edge n))
  | [] => ⟨[],1⟩
  | c::cs =>
    let tail := load cs
    ⟨match arc c with | some e=>e::tail.value | none=>tail.value,tail.work+8⟩

private theorem load_value (F : Formula n) : (load F).value=arcs F := by
  induction F with
  | nil => rfl
  | cons c F ih => cases h : arc c <;> simp [load,arcs,h] at ih ⊢ <;> exact ih

private theorem load_work (F : Formula n) : (load F).work=1+8*F.length := by
  induction F with
  | nil => rfl
  | cons c F ih => simp [load,ih]; omega

private def step (es : List (Edge n)) (i j : Fin n) (e : Edge n) : Meter Bool :=
  if e.1==j then
    let search := scan (fun a=>⟨(e.2,i)==a,2⟩) es
    ⟨search.value,search.work+2⟩
  else ⟨false,2⟩

private theorem step_value (es : List (Edge n)) (i j : Fin n) (e : Edge n) :
    (step es i j e).value=(e.1==j && es.contains (e.2,i)) := by
  cases h : e.1==j <;> simp [step,h,scan_value,List.any_beq]

private theorem step_work (es : List (Edge n)) (i j : Fin n) (e : Edge n) :
    (step es i j e).work≤3*es.length+3 := by
  unfold step
  split
  · apply (Nat.add_le_add_right (scan_work _ es 2 (fun _=>Nat.le_refl 2)) 2).trans_eq
    ring
  · change 2≤3*es.length+3
    omega

private def pick (es : List (Edge n)) : List (Edge n)→Meter (List (Edge n))
  | [] => ⟨[],1⟩
  | e::rest =>
    let matchPath := scan (step es e.1 e.2) es
    let tail := pick es rest
    ⟨if matchPath.value then e::tail.value else tail.value,matchPath.work+tail.work+4⟩

private theorem pick_value (es rs : List (Edge n)) :
    (pick es rs).value=rs.filter (fun e=>returns es e.1 e.2) := by
  induction rs with
  | nil => rfl
  | cons e rs ih =>
    have eq : (scan (step es e.1 e.2) es).value=returns es e.1 e.2 := by
      simp only [scan_value,step_value,returns]
    cases h : returns es e.1 e.2 <;> simp [pick,eq,h,ih]

private theorem pick_work (es rs : List (Edge n)) :
    (pick es rs).work≤1+rs.length*(5+es.length*(3*es.length+4)) := by
  induction rs with
  | nil => simp [pick]
  | cons e rs ih =>
    have val := scan_work (step es e.1 e.2) es _ (step_work es e.1 e.2)
    rw [show 3*es.length+3+1=3*es.length+4 by omega] at val
    change _+_+4≤1+(rs.length+1)*(5+es.length*(3*es.length+4))
    rw [Nat.succ_mul]
    omega

/-- Extraction enumerates public binary records. There is no scan over
unused declared variables and no search over Boolean assignments. -/
def linkedReport (F : Formula n) : Meter (List (Edge n)) :=
  let es := load F
  let pairs := pick es.value es.value
  ⟨pairs.value,es.work+pairs.work+1⟩

theorem linkedReport_value (F : Formula n) : (linkedReport F).value=linked F := by
  simp [linkedReport,pick_value,load_value,linked]

private theorem linkBudget (F : Formula n) : (linkedReport F).work≤
    1+8*F.length+(1+F.length*(5+F.length*(3*F.length+4)))+1 := by
  have es := (emitted F).2
  have cap : (arcs F).length*(5+(arcs F).length*(3*(arcs F).length+4))≤
      F.length*(5+F.length*(3*F.length+4)) := by gcongr
  have work := pick_work (arcs F) (arcs F)
  simp only [linkedReport,load_value,load_work]
  omega

theorem linkedReport_work (F : Formula n) : (linkedReport F).work≤20*(F.length+1)^3 := by
  apply (linkBudget F).trans
  ring_nf; omega

def report (F : Formula n) : Meter (List (Equation n)) :=
  let pairs := linkedReport F
  ⟨pairs.value.map (fun e=>tie e.1 e.2),pairs.work+8*pairs.value.length+1⟩

theorem report_value (F : Formula n) : (report F).value=equations F := by
  simp [report,linkedReport_value,equations]

theorem report_work (F : Formula n) : (report F).work≤20*(F.length+1)^3 := by
  have size : (linked F).length≤F.length := (List.length_filter_le ..).trans (emitted F).2
  have work := linkBudget F
  simp only [report,linkedReport_value]
  apply le_trans (b:=1+8*F.length+(1+F.length*(5+F.length*(3*F.length+4)))+1+8*F.length+1)
  · omega
  · ring_nf; omega

def raw (w : Word) : Meter (Option (Σ p : Packed,List (Equation p.names.length))) :=
  let parsed := ClauseLocalBlocks.parsePacked w
  match parsed.value with
  | none => ⟨none,parsed.work+1⟩
  | some p =>
    let job := report p.formula
    ⟨some ⟨p,job.value⟩,parsed.work+job.work+2⟩

theorem raw_value (w : Word) : (raw w).value=(SpectralRawFormula.parse w).map
    (fun p=>⟨p,equations p.formula⟩) := by
  cases h : SpectralRawFormula.parse w <;> simp [raw,ClauseLocalBlocks.parsePacked_value,h,report_value]

theorem raw_work (w : Word) : (raw w).work≤57*(w.length+1)^3 := by
  have parsed := ClauseLocalBlocks.parsePacked_work w
  cases h : SpectralRawFormula.parse w with
  | none => simp only [raw,ClauseLocalBlocks.parsePacked_value,h]; ring_nf at *; omega
  | some p =>
    have size := (SpectralRawFormula.parameter_bounds w p h).2.1
    have le : 20*(p.formula.length+1)^3≤20*(w.length+1)^3 := by gcongr
    have done_ := (report_work p.formula).trans le
    simp only [raw,ClauseLocalBlocks.parsePacked_value,h]
    ring_nf at *; omega

end PhysicalPnp.ClauseImplicationTriangles
