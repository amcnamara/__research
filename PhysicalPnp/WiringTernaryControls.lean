import PhysicalPnp.WiringTernaryFixtures
import PhysicalPnp.WiringTernarySections

/-! Matched controls and exact boundaries of the affine certificate.
A six-site affine line is covered by the three coordinate hyperplanes.
A five-site positive input also defeats the first-sparse-column heuristic. -/
namespace PhysicalPnp.WiringTernary

open WiringResidue (Wiring base formula)
open SharingCircle (Triple)

open Fixtures (line stalled variant)

def offsets : Vector Scalar 6 := #v[0,2,2,2,0,1]
def affineOK (W : Wiring V) (v : V→Scalar) := W.all (fun t=>v t.a+v t.b+v t.c==1)
@[simp] theorem affineOK_iff (W : Wiring V) (v : V→Scalar) : affineOK W v=true ↔ Satisfies W v := by
  simp [affineOK,Satisfies]

private theorem line_equations (y : Point 6) : Satisfies line y ↔
    y 0+y 1+y 2=1 ∧ y 0+y 1+y 3=1 ∧ y 0+y 2+y 3=1 ∧ y 0+y 4+y 5=1 ∧ y 1+y 2+y 4=1 := by
  simp [Satisfies,line]

theorem line_solutions (y : Point 6) :
    Satisfies line y ↔ ∃c : Scalar,y=fun i=>offsets.get i+c := by
  constructor
  · rw [line_equations]
    rintro ⟨a,b,c,d,e⟩
    have bc : y 2=y 3:=add_left_cancel (b.trans a.symm).symm
    have ab : y 1=y 2:=by exact add_left_cancel (add_right_cancel (b.trans c.symm))
    have eq1 : y 1=2+y 0 := by
      have identity : ∀x z : Scalar,x+z+z=1 → z=2+x:=by decide
      exact identity _ _ (by simpa [←ab] using a)
    have eq4 : y 4=y 0 := by
      have h : y 1+y 2+y 4=y 1+y 2+y 0:=by simpa only [add_comm (y 1+y 2),add_assoc] using e.trans a.symm
      exact add_left_cancel h
    have eq5 : y 5=1+y 0 := by
      have identity : ∀x z : Scalar,x+x+z=1 → z=1+x:=by decide
      exact identity _ _ (by simpa [eq4] using d)
    refine ⟨y 0,funext fun i=>?_⟩
    fin_cases i <;> simp [offsets,Vector.get,←bc,←ab,eq1,eq4,eq5] <;> decide
  · rintro ⟨s,rfl⟩
    apply translate
    exact (affineOK_iff ..).mp (by decide)

theorem line_exactly_three : Fintype.card {y : Point 6 // affineOK line y=true}=3 := by
  let e : {y : Point 6 // affineOK line y=true} ≃ Scalar := {
    toFun := fun y=>y.1 0
    invFun := fun c=>⟨fun i=>offsets.get i+c,(affineOK_iff ..).mpr ((line_solutions _).mpr ⟨c,rfl⟩)⟩
    left_inv := by
      rintro ⟨y,h⟩;obtain ⟨s,rfl⟩:=(line_solutions y).mp ((affineOK_iff ..).mp h)
      apply Subtype.ext;funext i;simp [offsets,Vector.get]
    right_inv := by intro s;simp [offsets,Vector.get] }
  exact (Fintype.card_congr e).trans (by decide)

theorem line_no : ¬HistoryCNF.BinarySAT (HistoryCNF.serialize (formula line)) := by
  rw [raw_iff]
  rintro ⟨y,h,nz⟩
  obtain ⟨s,rfl⟩:=(line_solutions y).mp h
  have cover : ∀s : Scalar,∃i : Fin 6,offsets.get i+s=0:=by decide
  obtain ⟨i,z⟩:=cover s
  exact nz i z

theorem stalled_yes : HistoryCNF.BinarySAT (HistoryCNF.serialize (formula stalled)) := by
  rw [HistoryCNF.serialize_sat_iff]
  exact ⟨(#v[false,false,true,false,true]).get,by decide⟩

def localCase (m : Fin 3) : Wiring (Fin 7) :=
  if m=0 then base false else if m=1 then base true else variant

theorem localCase_yes (i : Fin 3) (h : i≠0) : ∃v,solve (localCase i)=.witness v := by
  by_cases a:i=1 <;> simp [localCase,h,a,Fixtures.yes_answer,Fixtures.alt_answer]

theorem distinct_witnesses : ∀a : Fin 7→Bool,
    (formula (base true)).eval a=true → (formula variant).eval a=false := by decide +kernel

def batch (cases : Fin k→Fin 3) := WiringResidue.emit (Sections.cells (localCase ∘ cases))

private theorem only_positive (cases : Fin k→Fin 3) (sat : HistoryCNF.BinarySAT (batch cases)) :
    ∀i,cases i≠0 := by
    intro i nope
    obtain ⟨F,raw,a,sat⟩:=sat
    rw [batch,Sections.named] at raw
    obtain rfl:=Option.some.inj raw
    have localSat : (formula (base false)).eval (a ∘ Sections.label i.val)=true := by
      apply (WiringResidue.checks ..).mpr
      intro t ht
      apply ((WiringResidue.checks ..).mp sat (WiringResidue.move (Sections.label i.val) t) ?_)
      apply List.mem_flatMap.mpr
      refine ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨t,?_,rfl⟩⟩
      simpa [Function.comp_apply,nope,localCase] using ht
    exact solve_inconsistent _ Fixtures.no_answer ⟨_,(lift_models ..).mp localSat⟩

theorem batch_read (cases : Fin k→Fin 3) :
    (Sections.read (batch cases)).isSome=true ↔ ∀i,cases i≠0 := by
  constructor
  · intro ok
    obtain ⟨a,ha⟩:=Option.isSome_iff_exists.mp ok
    obtain ⟨F,raw,sat⟩:=Sections.read_sound _ _ ha
    exact only_positive cases ⟨F,raw,a,sat⟩
  · intro good
    apply Sections.read_all
    · exact fun i=>(by decide : ∀j : Fin 3,(localCase j).length=6) (cases i)
    · exact fun i=>localCase_yes _ (good i)

theorem batch_sat (cases : Fin k→Fin 3) :
    HistoryCNF.BinarySAT (batch cases) ↔ (Sections.read (batch cases)).isSome=true := by
  constructor
  · exact fun h=>(batch_read cases).mpr (only_positive cases h)
  · intro h
    obtain ⟨a,ha⟩:=Option.isSome_iff_exists.mp h
    obtain ⟨F,raw,sat⟩:=Sections.read_sound _ _ ha
    exact ⟨F,raw,a,sat⟩

end PhysicalPnp.WiringTernary
