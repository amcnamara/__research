import PhysicalPnp.LocalReferenceSpin
import PhysicalPnp.WiringResidue

/-! A public compiler from arbitrary signed CNFs to positive exact-one
triples. Each original occurrence has a prefix-OR gate with three private
bits. Its three ternary equations determine those bits and the next prefix
uniquely, even if a source literal or a whole clause occurs several times. -/

namespace PhysicalPnp.WiringSATTriples

open Std.Sat (CNF)
open LocalReferenceSpin (Formula ClauseId Acc Occ literal allOccurrences literalCount)
open SharingCircle (Triple)
open WiringResidue (Wiring)
open private partialOr or_next formula_all from PhysicalPnp.LocalReferenceSpin

abbrev Site (F : Formula n) := Fin 4 ⊕ ((Fin n × Bool) ⊕ ((Acc F × Bool) ⊕ (Occ F × Fin 3)))

def fixed (F : Formula n) (i : Fin 4) : Site F := .inl i
def data (F : Formula n) (i : Fin n) (s : Bool) : Site F := .inr (.inl (i,s))
def stage (F : Formula n) (p : Acc F) (s : Bool) : Site F := .inr (.inr (.inl (p,s)))
def aux (F : Formula n) (g : Occ F) (i : Fin 3) : Site F := .inr (.inr (.inr (g,i)))

def before (g : Occ F) : Acc F := ⟨g.1,g.2.castSucc⟩
def after_ (g : Occ F) : Acc F := ⟨g.1,g.2.succ⟩

def stages (F : Formula n) : List (Acc F) :=
  (List.finRange F.length).flatMap (fun c => (List.finRange (F[c].length+1)).map (Sigma.mk c))

def anchors (F : Formula n) : Wiring (Site F) := [
  ⟨fixed F 0,fixed F 1,fixed F 2⟩,
  ⟨fixed F 0,fixed F 1,fixed F 3⟩,
  ⟨fixed F 0,fixed F 2,fixed F 3⟩]

def dataPair (F : Formula n) (i : Fin n) : Triple (Site F) :=
  ⟨data F i true,data F i false,fixed F 1⟩

def stagePair (F : Formula n) (p : Acc F) : Triple (Site F) :=
  ⟨stage F p true,stage F p false,fixed F 1⟩

def pins (F : Formula n) (c : ClauseId F) : Wiring (Site F) := [
  ⟨stage F ⟨c,0⟩ false,fixed F 1,fixed F 2⟩,
  ⟨stage F ⟨c,Fin.last _⟩ true,fixed F 1,fixed F 2⟩]

/-- For previous prefix `a`, literal truth `b`, next prefix `z`, and
private bits `u,v,s`, the equations say `u+v=b`, `u+a=z`, and `v+s=a`. -/
def gate (F : Formula n) (g : Occ F) : Wiring (Site F) := [
  ⟨aux F g 0,aux F g 1,data F (literal F g).1 (!(literal F g).2)⟩,
  ⟨aux F g 0,stage F (before g) true,stage F (after_ g) false⟩,
  ⟨aux F g 1,stage F (before g) false,aux F g 2⟩]

def compile (F : Formula n) : Wiring (Site F) :=
  anchors F ++ (List.finRange n).map (dataPair F) ++ (stages F).map (stagePair F) ++
  (List.finRange F.length).flatMap (pins F) ++ (allOccurrences F).flatMap (gate F)

def Checks (W : Wiring α) (y : α → Bool) := ∀ t∈W,t.Holds y

@[simp] theorem stage_mem (F : Formula n) (p : Acc F) : p∈stages F := by
  obtain ⟨c,k⟩ := p
  simp [stages]

@[simp] theorem occurrence_mem (F : Formula n) (g : Occ F) : g∈allOccurrences F := by
  obtain ⟨c,k⟩ := g
  simp [allOccurrences]

structure Parts (F : Formula n) (y : Site F → Bool) : Prop where
  constants : Checks (anchors F) y
  inputs : ∀i,(dataPair F i).Holds y
  states : ∀p,(stagePair F p).Holds y
  ends : ∀c,Checks (pins F c) y
  gates : ∀g,Checks (gate F g) y

theorem parts (F : Formula n) (y : Site F → Bool) : Checks (compile F) y ↔ Parts F y := by
  simp only [compile,Checks,List.forall_mem_append,List.forall_mem_map,List.forall_mem_flatMap,
    List.mem_finRange,stage_mem,occurrence_mem,true_implies]
  exact ⟨fun ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ => ⟨a,b,c,d,e⟩,fun h => ⟨⟨⟨⟨h.constants,h.inputs⟩,h.states⟩,h.ends⟩,h.gates⟩⟩

private def one (a b c : Bool) := a.toNat+b.toNat+c.toNat=1

private theorem fix_test : ∀ t a b c : Bool,
    (one t a b ∧ one t a c ∧ one t b c) ↔ t=true ∧ a=false ∧ b=false ∧ c=false := by
  unfold one
  decide

private theorem fix_iff (F : Formula n) (y : Site F → Bool) :
    Checks (anchors F) y ↔ y (fixed F 0)=true ∧ y (fixed F 1)=false ∧
      y (fixed F 2)=false ∧ y (fixed F 3)=false := by
  simpa only [Checks,anchors,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,Triple.Holds,one] using fix_test (y (fixed F 0)) (y (fixed F 1)) (y (fixed F 2)) (y (fixed F 3))

private theorem complementary : ∀ a b : Bool,one a b false ↔ b=(!a) := by unfold one; decide
private theorem unary : ∀ a : Bool,one a false false ↔ a=true := by unfold one; decide

private def part (a b : Bool) : Fin 3 → Bool := ![!a && b,a && b,a && !b]

private theorem gate_test : ∀ a b z u v s : Bool,
    (one u v (!b) ∧ one u a (!z) ∧ one v (!a) s) ↔
      z=(a||b) ∧ u=part a b 0 ∧ v=part a b 1 ∧ s=part a b 2 := by
  unfold one
  decide

def project (F : Formula n) (y : Site F → Bool) (i : Fin n) := y (data F i true)

private def polarity (b s : Bool) := if s then b else !b

private theorem pol_pos (b : Bool) : polarity b true=b := rfl
private theorem pol_neg (b : Bool) : polarity b false=(!b) := rfl

private theorem opposite : ∀ x s : Bool, polarity x (!s) = !(x==s) := by decide

def extend (F : Formula n) (x : Fin n → Bool) : Site F → Bool
  | .inl i => decide (i=0)
  | .inr (.inl (i,s)) => polarity (x i) s
  | .inr (.inr (.inl (p,s))) => polarity (partialOr F x p.1 p.2.val) s
  | .inr (.inr (.inr (g,i))) =>
    part (partialOr F x g.1 g.2.val) (x (literal F g).1 == (literal F g).2) i

@[simp] theorem project_extend (F : Formula n) (x : Fin n → Bool) : project F (extend F x)=x := rfl

theorem extend_ok (F : Formula n) (x : Fin n → Bool) (model_ : F.eval x=true) :
    Checks (compile F) (extend F x) := by
  apply (parts F _).mpr
  constructor
  · exact (fix_iff F _).mpr ⟨rfl,rfl,rfl,rfl⟩
  · intro i; exact (complementary ..).mpr rfl
  · intro p; exact (complementary ..).mpr rfl
  · intro c
    have last_ : partialOr F x c F[c].length=true := by
      simpa [partialOr,CNF.Clause.eval] using (formula_all F x).mp model_ c
    simp only [pins,Checks,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨(unary _).mpr rfl,(unary _).mpr last_⟩
  · rintro ⟨c,j⟩
    have exact_ := (gate_test (partialOr F x c j.val) (x (literal F ⟨c,j⟩).1 == (literal F ⟨c,j⟩).2)
      (partialOr F x c (j.val+1)) _ _ _).mpr ⟨or_next ..,rfl,rfl,rfl⟩
    simpa only [Checks,gate,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
      and_true,Triple.Holds,aux,extend,data,stage,before,after_,opposite,pol_pos,pol_neg,one,
      Bool.false_eq_true,if_false,if_true,Fin.coe_castSucc,Fin.val_succ] using exact_

theorem reconstruct (F : Formula n) (y : Site F → Bool) (model_ : Checks (compile F) y) :
    F.eval (project F y)=true ∧ y=extend F (project F y) := by
  let x := project F y
  let acc (p : Acc F) := y (stage F p true)
  let lit (g : Occ F) := x (literal F g).1 == (literal F g).2
  have checked := (parts F y).mp model_
  obtain ⟨ton,off,off2,off3⟩ := (fix_iff F y).mp checked.constants
  have data_value (i : Fin n) (s : Bool) : y (data F i s)=polarity (x i) s := by
    cases s with
    | true => rfl
    | false =>
      have h := checked.inputs i
      change one (x i) (y (data F i false)) (y (fixed F 1)) at h
      rw [off] at h
      exact (complementary ..).mp h
  have stage_value (p : Acc F) (s : Bool) : y (stage F p s)=polarity (acc p) s := by
    cases s with
    | true => rfl
    | false =>
      have h := checked.states p
      change one (acc p) (y (stage F p false)) (y (fixed F 1)) at h
      rw [off] at h
      exact (complementary ..).mp h
  have ends (c : ClauseId F) : acc ⟨c,0⟩=false ∧ acc ⟨c,Fin.last _⟩=true := by
    have h := checked.ends c
    simp only [Checks,pins,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
      and_true,Triple.Holds,stage_value,off,off2] at h
    have start := (unary _).mp h.1
    change (!acc ⟨c,0⟩)=true at start
    exact ⟨by simpa using start,(unary _).mp h.2⟩
  have gates (g : Occ F) : acc (after_ g)=(acc (before g)||lit g) ∧
      ∀ i,y (aux F g i)=part (acc (before g)) (lit g) i := by
    have h := checked.gates g
    simp only [Checks,gate,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
      and_true,Triple.Holds,data_value,opposite,stage_value,pol_pos,pol_neg,Bool.false_eq_true,
      if_false,if_true] at h
    obtain ⟨step,u,v,s⟩ := (gate_test (acc (before g)) (lit g) (acc (after_ g)) _ _ _).mp h
    exact ⟨step,fun i => by fin_cases i; exacts [u,v,s]⟩
  have accum (c : ClauseId F) (j : Fin (F[c].length+1)) :
      acc ⟨c,j⟩=partialOr F x c j.val := by
    induction j using Fin.induction with
    | zero => exact (ends c).1
    | succ j ih =>
      simp only [Fin.coe_castSucc] at ih
      rw [Fin.val_succ,or_next,←ih]
      exact (gates ⟨c,j⟩).1
  constructor
  · apply (formula_all F x).mpr
    intro c
    have last_ := (accum c (Fin.last _)).symm.trans (ends c).2
    simpa [partialOr,CNF.Clause.eval] using last_
  · funext v
    rcases v with i | (⟨i,s⟩ | (⟨⟨c,j⟩,s⟩ | ⟨⟨c,j⟩,i⟩))
    · fin_cases i; exacts [ton,off,off2,off3]
    · exact data_value i s
    · exact (stage_value ⟨c,j⟩ s).trans (congrArg (fun z => polarity z s) (accum c j))
    · exact ((gates ⟨c,j⟩).2 i).trans (congrArg (fun z => part z (lit ⟨c,j⟩) i) (accum c j.castSucc))

theorem feasible (F : Formula n) : (∃ y,Checks (compile F) y) ↔ ∃x,F.eval x=true :=
  ⟨fun ⟨y,ok⟩ => ⟨_,(reconstruct F y ok).1⟩,fun ⟨x,ok⟩ => ⟨_,extend_ok F x ok⟩⟩

def modelEquiv (F : Formula n) :
    {y : Site F → Bool // Checks (compile F) y} ≃ ParsimoniousCNF.Models F where
  toFun y := ⟨project F y.val,(reconstruct F y.val y.property).1⟩
  invFun x := ⟨extend F x.val,extend_ok F x.val x.property⟩
  left_inv y := Subtype.ext (reconstruct F y.val y.property).2.symm
  right_inv _ := rfl

end PhysicalPnp.WiringSATTriples
