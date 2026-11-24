import PhysicalPnp.VerifierMaskEntropy
import PhysicalPnp.SpectralRawFormula

/-! Independent flags are attached to literal occurrences, including repeated
occurrences of the identical signed name. The raw input retains its spelling. -/
namespace PhysicalPnp.VerifierMaskRigidity

open Std.Sat
open BinarySATGrammar
open BinarySATRaw (value meaning)
open private erase input_formula chosen choices marked_formula chosen_iff agreement eval_raw from PhysicalPnp.BinarySATGrammar

abbrev Flags (R : BinarySATRaw.Formula) := (j : Fin R.length) → Fin (R.get j).length → Bool

private def notes (c : List BinarySATRaw.Literal) (f : Fin c.length→Bool) : List Marked :=
  List.ofFn (fun i=>(c.get i,f i))

def marked (R : BinarySATRaw.Formula) (f : Flags R) : MarkedFormula :=
  List.ofFn (fun j=>notes (R.get j) (f j))

def mask (R : BinarySATRaw.Formula) (f : Flags R) : Word := (formTape (marked R f)).map Prod.snd

private theorem erased (R : BinarySATRaw.Formula) (f : Flags R) : erase (marked R f)=R := by
  have row (c : List BinarySATRaw.Literal) (w : Fin c.length→Bool) :
      (notes c w).map Prod.fst=c := by apply List.ext_getElem <;> simp [notes]
  apply List.ext_getElem <;> simp [erase,marked,row]

private def Delimits (emit : α→Tape) := ∀ a b x y,emit a++x=emit b++y → a=b ∧ x=y

private theorem frame_delimits {emit : α→Tape} (h : Delimits emit) : Delimits (frameTape emit) := by
  intro as bs x y eq
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => exact ⟨rfl,(List.cons.inj eq).2⟩
    | cons b bs => simp [frameTape] at eq
  | cons a as ih =>
    cases bs with
    | nil => simp [frameTape] at eq
    | cons b bs =>
      have inner : emit a++(frameTape emit as++x)=emit b++(frameTape emit bs++y) := by
        simpa [frameTape,List.append_assoc] using eq
      obtain ⟨rfl,tail⟩:=h _ _ _ _ inner
      obtain ⟨rfl,rest⟩:=ih _ tail
      exact ⟨rfl,rest⟩

private theorem tape_injective : Function.Injective formTape := by
  have ds : Delimits digitTape := frame_delimits (by intro a b x y h; simpa using h)
  have lit : Delimits litTape := by
    rintro ⟨⟨u,s⟩,p⟩ ⟨⟨v,t⟩,q⟩ x y h
    have h' : (s=t ∧ p=q) ∧ digitTape u++x=digitTape v++y := by simpa [litTape] using h
    obtain ⟨rfl,rfl⟩:=ds _ _ _ _ h'.2
    simp [h'.1.1,h'.1.2]
  have chain := frame_delimits (frame_delimits lit)
  intro a b eq
  exact (chain a b [] [] (by simpa [formTape,clauseTape] using eq)).1

private theorem marked_injective (R : BinarySATRaw.Formula) : Function.Injective (marked R) := by
  intro f g h
  funext j i
  have row := congrArg (fun rows : MarkedFormula=>(rows[j.val]?).getD []) h
  have bit := congrArg (fun c : List Marked=>(c[i.val]?).map Prod.snd) row
  simpa [marked,notes,j.isLt,i.isLt] using bit

theorem mask_injective (R : BinarySATRaw.Formula) : Function.Injective (mask R) := by
  intro f g eq
  have left (w : Flags R) : (formTape (marked R w)).map Prod.fst=BinarySATRaw.code R := by
    rw [input_formula,erased]
  have paired (w : Flags R) : (BinarySATRaw.code R).zip (mask R w)=formTape (marked R w) := by
    unfold mask; rw [←left w]; simp [List.zip_map']
  apply marked_injective R
  apply tape_injective
  rw [←paired f,←paired g,eq]

def truth (a : ℕ→Bool) (l : ℕ×Bool) := a l.1 == l.2

def full (R : BinarySATRaw.Formula) (a : ℕ→Bool) : Flags R :=
  fun j i=>truth a (value ((R.get j).get i))

/-- Every selected occurrence is true for the common assignment and every
clause has a selected occurrence. Both checks retain repeated occurrences. -/
def Supported (R : BinarySATRaw.Formula) (a : ℕ→Bool) (f : Flags R) : Prop :=
  (∀j,∃i,f j i=true) ∧ ∀j i,f j i=true → full R a j i=true

theorem accepts_mask (R : BinarySATRaw.Formula) (a : ℕ→Bool) (f : Flags R) (h : Supported R a f) :
    BinarySATVerifier.accepts (BinarySATRaw.code R) (mask R f)=true := by
  let T:=formTape (marked R f)
  have inp : T.map Prod.fst=BinarySATRaw.code R := (input_formula _).trans (congrArg _ (erased R f))
  have cov : Covered (marked R f) := by
    intro c hc
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hc
    obtain ⟨i,hi⟩:=h.1 j
    exact List.any_eq_true.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,hi⟩
  have same : Consistent (choices (marked R f)) := by
    refine (agreement _).mpr ⟨a,(chosen_iff _ _).mpr ?_⟩
    intro c hc l hl yes
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hc
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hl
    exact beq_iff_eq.mp (h.2 j i yes)
  rw [BinarySATMembership.accepts_iff,←inp]
  change (T.map Prod.snd).length=(T.map Prod.fst).length ∧
    valid (T.map Prod.fst) (T.map Prod.snd)=true ∧ Consistent (chosen T)
  refine ⟨by simp,decide_eq_true ?_,?_⟩
  · change run .top ((T.map Prod.fst).zip (T.map Prod.snd))=.done
    rw [List.zip_map']; simpa using (run_iff T).mpr ⟨_,rfl,cov⟩
  · exact (marked_formula _).symm ▸ same

theorem full_supported (R : BinarySATRaw.Formula) (a : ℕ→Bool) (sat : (meaning R).eval a=true) :
    Supported R a (full R a) := by
  refine ⟨fun j=>?_,fun _ _ h=>h⟩
  obtain ⟨l,member,yes⟩:=(eval_raw R a).mp sat (R.get j) (List.get_mem _ _)
  obtain ⟨i,eq⟩:=List.mem_iff_get.mp member
  refine ⟨i,beq_iff_eq.mpr ?_⟩
  change a (value ((R.get j).get i)).1=(value ((R.get j).get i)).2
  rwa [eq]

theorem full_accepts (R : BinarySATRaw.Formula) (a : ℕ→Bool) (sat : (meaning R).eval a=true) :
    BinarySATVerifier.accepts (BinarySATRaw.code R) (mask R (full R a))=true :=
  accepts_mask _ _ _ (full_supported R a sat)

end PhysicalPnp.VerifierMaskRigidity
