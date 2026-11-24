import PhysicalPnp.ClauseLocalAffineLinear
import PhysicalPnp.SpectralRawFormula

/-! A sufficient linear subsystem of an arbitrary CNF. The parity in each
row counts literal occurrences, so equal names cancel in pairs and negative
signs shift the right-hand side. An odd true count forces the disjunction. -/
namespace PhysicalPnp.VerifierMaskParityRepair

open Std.Sat
open ClauseLocalAffine (Equation Bits Satisfies holds)
open scoped symmDiff

private def xorTrue (c : CNF.Clause α) (a : α→Bool) : Bool :=
  c.foldr (fun l rest=>(a l.1 == l.2) ^^ rest) false

private theorem odd_bool (t : ℕ) : Odd t ↔ t%2=1 := Nat.odd_iff

private theorem xor_count (c : CNF.Clause α) (a : α→Bool) :
    xorTrue c a=decide (c.countP (fun l=>a l.1 == l.2)%2=1) := by
  induction c with
  | nil=>rfl
  | cons l c ih=>
    change ((a l.1 == l.2) ^^ xorTrue c a)=_
    rw [ih,List.countP_cons]
    cases h : (a l.1 == l.2) <;> simp only [Bool.false_xor,Bool.true_xor,ite_true,ite_false,
      Bool.false_eq_true,Nat.add_zero]
    by_cases e : c.countP (fun l=>a l.1 == l.2)%2=1
    · have no : ¬ (c.countP (fun l=>a l.1 == l.2)+1)%2=1 := by omega
      simp [e,no]
    · have yes : (c.countP (fun l=>a l.1 == l.2)+1)%2=1 := by omega
      simp [e,yes]

def equation : CNF.Clause (Fin n)→Equation n
  | []=>(∅,true)
  | (i,b)::tail=>
    let e:=equation tail
    ({i} ∆ e.1,(!b) ^^ e.2)

private theorem eq_test (c : CNF.Clause (Fin n)) (a : Bits n) :
    (ClauseWalsh.parity (equation c).1 a == (equation c).2)=xorTrue c a := by
  induction c with
  | nil=>simp [equation,xorTrue]
  | cons l c ih=>
    rcases l with ⟨i,b⟩
    change (ClauseWalsh.parity ({i} ∆ (equation c).1) a == ((!b) ^^ (equation c).2))=
      ((a i == b) ^^ xorTrue c a)
    rw [ClauseWalsh.parity_symmDiff,ClauseWalsh.parity_singleton,←ih]
    cases a i <;> cases b <;> cases ClauseWalsh.parity (equation c).1 a <;> cases (equation c).2 <;> rfl

def OddRows (F : CNF α) (a : α→Bool) :=
  ∀c∈F,Odd (c.countP (fun l=>a l.1 == l.2))

theorem compiled_iff (F : CNF (Fin n)) (a : Bits n) :
    Satisfies (F.map equation) a ↔ OddRows F a := by
  have row (c : CNF.Clause (Fin n)) :
      holds (equation c) a ↔ Odd (c.countP (fun l=>a l.1 == l.2)) := by
    calc
      _ ↔ (ClauseWalsh.parity (equation c).1 a == (equation c).2)=true := beq_iff_eq.symm
      _ ↔ _ := by rw [eq_test,xor_count,decide_eq_true_eq,odd_bool]
  simp only [Satisfies,OddRows,List.mem_map,forall_exists_index,and_imp,
    forall_apply_eq_imp_iff₂,row]

theorem odd_sat (F : CNF α) (a : α→Bool) (odd : OddRows F a) : F.eval a=true := by
  rw [CNF.eval,List.all_eq_true]
  intro c hc
  have pos : 0<c.countP (fun l=>a l.1 == l.2) := by
    have rem := (odd_bool _).mp (odd c hc)
    omega
  simpa only [CNF.Clause.eval,List.any_eq_true,beq_iff_eq] using List.countP_pos_iff.mp pos

private theorem relabel_odd (F : CNF α) (f : α→β) (a : β→Bool) :
    OddRows (F.relabel f) a ↔ OddRows F (a ∘ f) := by
  simp [OddRows,CNF.relabel,CNF.Clause.relabel,List.countP_map,Function.comp_def]

/-- Use only the densely packed occurring names. The assignment returned for
ordinary natural addresses defaults to false on names absent from the file. -/
def oddModel (F : CNF ℕ) : Option (ℕ→Bool) :=
  let p:=SpectralRawFormula.pack F
  (ClauseLocalAffine.candidate (p.formula.map equation)).map (SpectralRawFormula.extend p)

private theorem extend_odd (F : CNF ℕ) (x : Fin (SpectralRawFormula.pack F).names.length→Bool) :
    OddRows F (SpectralRawFormula.extend (SpectralRawFormula.pack F) x) ↔
      OddRows (SpectralRawFormula.pack F).formula x := by
  let p:=SpectralRawFormula.pack F
  let a:=SpectralRawFormula.extend p x
  calc
    OddRows F a ↔ OddRows (p.formula.relabel p.names.get) a :=
      (congrArg (fun G=>OddRows G a) (SpectralRawFormula.restore F).symm).to_iff
    _ ↔ OddRows p.formula (SpectralRawFormula.restrict p a) := relabel_odd _ _ _
    _ ↔ _ := (congrArg (OddRows p.formula) (SpectralRawFormula.restrict_extend F x)).to_iff

private theorem some_map (f : α→β) (o : Option α) : (o.map f).isSome=true ↔ ∃a,o=some a := by
  cases o <;> simp

theorem oddModel_iff (F : CNF ℕ) : (oddModel F).isSome=true ↔ ∃a,OddRows F a := by
  let p:=SpectralRawFormula.pack F
  change ((ClauseLocalAffine.candidate (p.formula.map equation)).map _).isSome=true ↔ _
  rw [some_map,ClauseLocalAffine.candidate_iff]
  simp only [compiled_iff]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨_,(extend_odd F x).mpr h⟩
  · rintro ⟨a,h⟩
    have h' : OddRows (p.formula.relabel p.names.get) a :=
      (congrArg (fun G=>OddRows G a) (SpectralRawFormula.restore F).symm).mp h
    exact ⟨a ∘ p.names.get,(relabel_odd _ _ _).mp h'⟩

theorem oddModel_sound (F : CNF ℕ) (a : ℕ→Bool) (hit : oddModel F=some a) : F.eval a=true := by
  let p:=SpectralRawFormula.pack F
  obtain ⟨x,h,eq⟩:=Option.map_eq_some_iff.mp (show (ClauseLocalAffine.candidate (p.formula.map equation)).map _=some a from hit)
  subst a
  exact odd_sat _ _ ((extend_odd F x).mpr ((compiled_iff _ _).mp (ClauseLocalAffine.candidate_sound _ x h)))

theorem oddModel_complete (F : CNF ℕ) (a : ℕ→Bool)
    (odd : ∀ c∈F,Odd (c.countP (fun l=>a l.1 == l.2))) : (oddModel F).isSome=true :=
  (oddModel_iff F).mpr ⟨a,odd⟩

theorem matrix_budget (F : CNF (Fin n)) :
    let run:=ParityBasis.Dense.report (ClauseLocalAffine.lhs (F.map equation))
    run.siteReads≤(2*n+1)*F.length^2 ∧ run.xors≤n*F.length^2 ∧ run.pivotEntries≤n*F.length := by
  simpa only [List.length_map] using ClauseLocalAffine.elimination_budget (F.map equation)

end PhysicalPnp.VerifierMaskParityRepair
