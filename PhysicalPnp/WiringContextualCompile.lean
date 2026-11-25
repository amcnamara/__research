import PhysicalPnp.WiringContextualEvents
import PhysicalPnp.WiringProjective

/-! The public prefix-OR compiler only evaluates functions of one clause
at a time. A clause can therefore supply its own joint measurement, provided
that every occurrence of a source name has the same global projector. -/
namespace PhysicalPnp.WiringContextual

open Std.Sat (CNF)
open SharingCircle (Triple)
open LocalReferenceSpin (Formula ClauseId Acc Occ literal allOccurrences)
open WiringProjective (IsProjection BoardModel)
open private partialOr or_next from PhysicalPnp.LocalReferenceSpin
open private polarity complementary unary gate_test one opposite pol_pos pol_neg from
  PhysicalPnp.WiringSATTriples

structure ClauseLaw (c : CNF.Clause α) (P : α → Mat) extends Context where
  truth : Fin 3 → α → Bool
  satisfy : ∀ k,c.eval (truth k)=true
  agree : ∀ l∈c,toContext.event (fun k => truth k l.1)=P l.1

namespace Compiler

open WiringSATTriples hiding Site
abbrev Laws (F : Formula n) (P : Fin n → Mat) := (c : ClauseId F) → ClauseLaw F[c] P

def valuation (F : Formula n) (P : Fin n → Mat) (C : Laws F P) : WiringSATTriples.Site F → Mat
  | .inl i => if i=0 then 1 else 0
  | .inr (.inl (i,s)) => if s then P i else 1-P i
  | .inr (.inr (.inl (p,s))) => (C p.1).event (fun k => extend F ((C p.1).truth k) (stage F p s))
  | .inr (.inr (.inr (g,j))) => (C g.1).event (fun k => extend F ((C g.1).truth k) (aux F g j))

theorem valuation_projection (F : Formula n) (P : Fin n → Mat) (C : Laws F P)
    (proj : ∀i,IsProjection (P i)) (v : WiringSATTriples.Site F) : IsProjection (valuation F P C v) := by
  rcases v with i | (⟨i,s⟩ | (⟨p,s⟩ | ⟨g,j⟩))
  · by_cases h : i=0 <;> simp [valuation,h,WiringProjective.zero,WiringProjective.one]
  · cases s <;> simp [valuation,proj,WiringProjective.complement]
  · exact ⟨Context.event_idempotent ..,(Context.event_hermitian ..).eq⟩
  · exact ⟨Context.event_idempotent ..,(Context.event_hermitian ..).eq⟩

private def Local (F : Formula n) (c : ClauseId F) : WiringSATTriples.Site F → Prop
  | .inl _ => True
  | .inr (.inl (i,_)) => ∃ s,(i,s)∈F[c]
  | .inr (.inr (.inl (p,_))) => p.1=c
  | .inr (.inr (.inr (g,_))) => g.1=c

private theorem local_value (F : Formula n) (P : Fin n → Mat) (C : Laws F P) (c : ClauseId F)
    (v : WiringSATTriples.Site F) (member : Local F c v) :
    valuation F P C v = (C c).event (fun k => extend F ((C c).truth k) v) := by
  rcases v with i | (⟨i,s⟩ | (⟨⟨d,j⟩,s⟩ | ⟨⟨d,j⟩,s⟩))
  · by_cases h : i=0 <;> simp [valuation,extend,h,Context.event_true,Context.event_false]
  · obtain ⟨t,mem⟩ := member
    have eq_ := (C c).agree (i,t) mem
    cases s <;> simp [valuation,extend,polarity,Context.event_not,eq_]
  · change d=c at member; cases member; rfl
  · change d=c at member; cases member; rfl

private def LocalRow (F : Formula n) (c : ClauseId F) (t : Triple (WiringSATTriples.Site F)) :=
  Local F c t.a ∧ Local F c t.b ∧ Local F c t.c

private theorem lift_row (F : Formula n) (P : Fin n → Mat) (C : Laws F P) (c : ClauseId F)
    (t : Triple (WiringSATTriples.Site F)) (sites : LocalRow F c t)
    (holds : ∀k,t.Holds (extend F ((C c).truth k))) :
    valuation F P C t.a+valuation F P C t.b+valuation F P C t.c=1 := by
  rw [local_value F P C c _ sites.1,local_value F P C c _ sites.2.1,local_value F P C c _ sites.2.2]
  exact Context.exact_one _ _ _ _ holds

private theorem pins_hold (F : Formula n) (c : ClauseId F) (x : Fin n → Bool)
    (sat : F[c].eval x=true) : Checks (pins F c) (extend F x) := by
  have last_ : partialOr F x c F[c].length=true := by simpa [partialOr,CNF.Clause.eval] using sat
  simp only [pins,Checks,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨(unary _).mpr rfl,(unary _).mpr last_⟩

private theorem gates_hold (F : Formula n) (g : Occ F) (x : Fin n → Bool) :
    Checks (gate F g) (extend F x) := by
  obtain ⟨c,j⟩ := g
  have h := (gate_test (partialOr F x c j.val) (x (literal F ⟨c,j⟩).1 == (literal F ⟨c,j⟩).2)
    (partialOr F x c (j.val+1)) _ _ _).mpr ⟨or_next ..,rfl,rfl,rfl⟩
  simpa only [Checks,gate,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,Triple.Holds,aux,extend,data,stage,before,after_,opposite,pol_pos,pol_neg,one,
    Bool.false_eq_true,if_false,if_true,Fin.coe_castSucc,Fin.val_succ] using h

theorem valuation_rows (F : Formula n) (P : Fin n → Mat) (C : Laws F P) :
    ∀t∈compile F,valuation F P C t.a+valuation F P C t.b+valuation F P C t.c=1 := by
  simp only [compile,List.forall_mem_append,List.forall_mem_map,List.forall_mem_flatMap,
    List.mem_finRange,stage_mem,occurrence_mem,true_implies]
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · simp [WiringSATTriples.anchors,WiringSATTriples.fixed,valuation]
  · intro i; simp [dataPair,data,WiringSATTriples.fixed,valuation]
  · intro p
    exact lift_row F P C p.1 _ ⟨rfl,rfl,trivial⟩ (fun _ => (complementary ..).mpr rfl)
  · intro c t ht
    apply lift_row F P C c t _ (fun k => pins_hold F c _ ((C c).satisfy k) t ht)
    rcases List.mem_cons.mp ht with rfl | h
    · exact ⟨rfl,trivial,trivial⟩
    · rw [List.mem_singleton] at h; subst t; exact ⟨rfl,trivial,trivial⟩
  · intro g t ht
    apply lift_row F P C g.1 t _ (fun k => gates_hold F g ((C g.1).truth k) t ht)
    have member : literal F g ∈ F[g.1] := List.getElem_mem _
    rcases List.mem_cons.mp ht with rfl | h
    · exact ⟨rfl,rfl,⟨(literal F g).2,member⟩⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨rfl,rfl,rfl⟩
      · rw [List.mem_singleton] at h; subst t; exact ⟨rfl,rfl,rfl⟩

theorem valuation_model (F : Formula n) (P : Fin n → Mat) (C : Laws F P) (proj : ∀i,IsProjection (P i)) :
    BoardModel (compile F) (valuation F P C) :=
  ⟨valuation_projection F P C proj,valuation_rows F P C⟩

end Compiler
end PhysicalPnp.WiringContextual
