import PhysicalPnp.WiringTernary
import Mathlib.Tactic.FieldSimp

/-! Incremental Gaussian elimination of the original affine junction rows.
Substitution materializes each updated coefficient row and the entire chart.
The remaining parameters retain their original addresses. -/
namespace PhysicalPnp.WiringTernary

open SharingCircle (Triple)
open WiringResidue (Wiring formula)

instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Every ternary field element is its own multiplicative pseudoinverse. -/
def reciprocal (a : Scalar) : Scalar := a

@[simp] theorem reciprocal_eq (a : Scalar) : reciprocal a=a⁻¹ := by
  change a=a⁻¹
  by_cases h:a=0
  · simp [h]
  · exact (inv_eq_of_mul_eq_one_right ((by decide : ∀z:Scalar,z≠0→z*z=1) a h)).symm

def constraint (C : Chart n d) (a : Triple (Fin n)) : Form d :=
  (((C.get a.a).add (C.get a.b)).add (C.get a.c)).add (.const (-1))

theorem constraint_eval (C : Chart n d) (a : Triple (Fin n)) (s : Point d) :
    (constraint C a).eval s=realize C s a.a+realize C s a.b+realize C s a.c-1 := by simp [constraint,realize,sub_eq_add_neg]

def pivot (R : Form d) : Option (Fin d) := (List.finRange d).find? (fun j=>R.coef.get j != 0)

def contract (C : Chart n d) (R : Form d) (j : Fin d) : Chart n d :=
  C.map (fun A=>A.add (R.scale (-(A.coef.get j)*reciprocal (R.coef.get j))))

def repair (R : Form d) (j : Fin d) (s : Point d) :=
  Function.update s j (s j-R.eval s/R.coef.get j)

theorem contract_realize (C : Chart n d) (R : Form d) (j : Fin d) (s : Point d) :
    realize (contract C R j) s=realize C (repair R j s) := by
  funext i
  simp [realize,contract,repair,Vector.get,Form.update_eval,div_eq_mul_inv]
  ring

theorem repair_zero (R : Form d) (j : Fin d) (live : R.coef.get j≠0) (s : Point d) :
    R.eval (repair R j s)=0 := by
  rw [repair,Form.update_eval]
  field_simp
  ring

theorem pivot_none (R : Form d) (h : pivot R=none) (s : Point d) : R.eval s=R.bias := by
  have off (j:Fin d) : R.coef.get j=0:=by
    have no:=List.find?_eq_none.mp h j (List.mem_finRange j)
    simpa using no
  simp [Form.eval,off]

def oneRow (C : Chart n d) (a : Triple (Fin n)) : Option (Chart n d) :=
  let R:=constraint C a
  match pivot R with
  | none=>if R.bias=0 then some C else none
  | some j=>some (contract C R j)

def Image (C : Chart n d) (v : Point n) := ∃s,realize C s=v

def Represents (P : Option (Chart n d)) (v : Point n) : Prop :=
  match P with | none=>False | some C=>Image C v

theorem oneRow_spec (C : Chart n d) (a : Triple (Fin n)) (v : Point n) :
    Represents (oneRow C a) v ↔ Image C v ∧ v a.a+v a.b+v a.c=1 := by
  let R:=constraint C a
  have expression (s : Point d) : R.eval s=realize C s a.a+realize C s a.b+realize C s a.c-1:=constraint_eval ..
  unfold oneRow
  change Represents (match pivot R with
    | none=>if R.bias=0 then some C else none
    | some j=>some (contract C R j)) v ↔ _
  cases eq:pivot R with
  | none=>
    have condition (h : Image C v) : R.bias=0 ↔ v a.a+v a.b+v a.c=1 := by
      obtain ⟨s,rfl⟩:=h
      rw [←pivot_none R eq s,expression,sub_eq_zero]
    by_cases z:R.bias=0
    · simp only [z,if_true,Represents]
      exact ⟨fun h=>⟨h,(condition h).mp z⟩,And.left⟩
    · simp only [z,if_false,Represents,false_iff]
      rintro ⟨h,yes⟩;exact z ((condition h).mpr yes)
  | some j=>
    have live : R.coef.get j≠0:=by simpa using List.find?_some (p:=fun j=>R.coef.get j !=0) eq
    change Image (contract C R j) v ↔ _
    constructor
    · rintro ⟨s,eqv⟩
      rw [contract_realize] at eqv
      refine ⟨⟨_,eqv⟩,?_⟩
      have z:=repair_zero R j live s
      rwa [expression,eqv,sub_eq_zero] at z
    · rintro ⟨⟨s,rfl⟩,row⟩
      have z : R.eval s=0:=by rw [expression,row,sub_self]
      refine ⟨s,?_⟩
      rw [contract_realize,repair,z];simp

def rows : Wiring (Fin n)→Option (Chart n d)→Option (Chart n d)
  | [],C=>C
  | a::as,C=>match C with | none=>none | some G=>rows as (oneRow G a)

theorem rows_spec (W : Wiring (Fin n)) (C : Option (Chart n d)) (v : Point n) :
    Represents (rows W C) v ↔ Represents C v ∧ Satisfies W v := by
  induction W generalizing C with
  | nil=>simp [rows,Satisfies]
  | cons a as ih=>
    cases C with
    | none=>simp [rows,Represents]
    | some C=>
      rw [rows,ih,oneRow_spec]
      simp [Represents,Satisfies,forall_and, and_assoc]

def eliminate (W : Wiring (Fin n)) : Option (Chart n n) := rows W (some (identity n))

theorem eliminate_spec (W : Wiring (Fin n)) (v : Point n) :
    Represents (eliminate W) v ↔ Satisfies W v := by
  rw [eliminate,rows_spec]
  exact and_iff_right ⟨v,realize_identity v⟩

theorem chart_image (W : Wiring (Fin n)) (C : Chart n n) (ok : eliminate W=some C) (v : Point n) :
    (∃t,realize C t=v) ↔ Satisfies W v := by simpa [ok,Represents,Image] using eliminate_spec W v

theorem impossible (W : Wiring (Fin n)) (failed : eliminate W=none) :
    ¬HistoryCNF.BinarySAT (HistoryCNF.serialize (formula W)) := by
  rw [raw_iff]
  rintro ⟨v,hit,_⟩
  simpa [failed,Represents] using (eliminate_spec W v).mpr hit

theorem emit_iff_chart (W : Wiring (Fin n)) (C : Chart n n) (ok : eliminate W=some C) :
    HistoryCNF.BinarySAT (HistoryCNF.serialize (formula W)) ↔ ∃t,NowhereZero (realize C t) := by
  rw [raw_iff]
  exact ⟨fun ⟨v,h,nz⟩=>by obtain ⟨s,rfl⟩:=(chart_image W C ok v).mpr h;exact ⟨s,nz⟩,
    fun ⟨s,h⟩=>⟨_,(chart_image W C ok _).mp ⟨s,rfl⟩,h⟩⟩

end PhysicalPnp.WiringTernary
