import PhysicalPnp.ClauseLocalBlocks
import Mathlib.Logic.Equiv.Fin.Basic

/-! Separate all literal occurrences of an ordinary three-slot CNF, coupling
each clone back to the input bit by a cycle of three binary implications. -/
namespace PhysicalPnp.ClauseOccurrenceCycle

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)

abbrev Source (n m : ℕ) := Fin m → Fin 3 → Fin n × Bool
abbrev Occ (m : ℕ) := Fin m × Fin 3
abbrev Site (n m : ℕ) := Fin n ⊕ (Occ m ⊕ Occ m)
abbrev Tag (m : ℕ) := Fin m ⊕ (Occ m ⊕ (Occ m ⊕ Occ m))
abbrev Bits (n : ℕ) := Fin n → Bool

def sites (n m : ℕ) := n+(m*3+m*3)
def records (m : ℕ) := m+(m*3+(m*3+m*3))

def siteIndex (n m : ℕ) : Site n m ≃ Fin (sites n m) :=
  ((Equiv.refl _).sumCongr ((finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv

def tagIndex (m : ℕ) : Tag m ≃ Fin (records m) :=
  let two := (finProdFinEquiv (m:=m) (n:=3)).sumCongr (finProdFinEquiv (m:=m) (n:=3))
  let three := (finProdFinEquiv.sumCongr (two.trans finSumFinEquiv)).trans finSumFinEquiv
  ((Equiv.refl _).sumCongr three).trans finSumFinEquiv

def data (m : ℕ) (i : Fin n) := siteIndex n m (.inl i)
def clone (n : ℕ) (p : Occ m) := siteIndex n m (.inr (.inl p))
def relay (n : ℕ) (p : Occ m) := siteIndex n m (.inr (.inr p))
def origin (A : Source n m) (p : Occ m) := data m (A p.1 p.2).1

def original (A : Source n m) : Formula n := List.ofFn fun i=>List.ofFn (A i)
def implication (u v : Fin n) : CNF.Clause (Fin n) := [(u,false),(v,true)]

def row (A : Source n m) : Tag m → CNF.Clause (Fin (sites n m))
  | .inl i => List.ofFn fun j=>(clone n (i,j),(A i j).2)
  | .inr (.inl p) => implication (origin A p) (clone n p)
  | .inr (.inr (.inl p)) => implication (clone n p) (relay n p)
  | .inr (.inr (.inr p)) => implication (relay n p) (origin A p)

def formula (A : Source n m) : Formula (sites n m) := List.ofFn (row A ∘ (tagIndex m).symm)

def lift (A : Source n m) (x : Bits n) : Bits (sites n m) :=
  let occurrence (p : Occ m) := x (A p.1 p.2).1
  (Sum.elim x (Sum.elim occurrence occurrence)) ∘ (siteIndex n m).symm

def project (n m : ℕ) (y : Bits (sites n m)) : Bits n := y ∘ data m

@[simp] theorem project_lift (A : Source n m) (x : Bits n) : project n m (lift A x)=x := by
  funext i; simp [project,lift,data]

@[simp] theorem lift_data (A : Source n m) (x : Bits n) (i : Fin n) :
    lift A x (data m i)=x i := by simp [lift,data]

@[simp] theorem lift_clone (A : Source n m) (x : Bits n) (p : Occ m) :
    lift A x (clone n p)=x (A p.1 p.2).1 := by simp [lift,clone]

@[simp] theorem lift_relay (A : Source n m) (x : Bits n) (p : Occ m) :
    lift A x (relay n p)=x (A p.1 p.2).1 := by simp [lift,relay]

theorem formula_iff (A : Source n m) (y : Bits (sites n m)) :
    (formula A).eval y=true ↔ ∀ t,(row A t).eval y=true := by
  simp only [formula,CNF.eval,List.all_eq_true,List.mem_ofFn,forall_exists_index,forall_apply_eq_imp_iff₂,
    Function.comp_apply]
  constructor
  · intro h t; exact h _ (tagIndex m t) (by simp)
  · rintro h _ j rfl; exact h _

private theorem source_iff (A : Source n m) (x : Bits n) :
    (original A).eval x=true ↔ ∀ i,(CNF.Clause.eval x (List.ofFn (A i)))=true := by
  simp [original,CNF.eval,List.all_eq_true]

private theorem cloned_row (A : Source n m) (i : Fin m) (x : Bits n) :
    (row A (.inl i)).eval (lift A x)=CNF.Clause.eval x (List.ofFn (A i)) := by
  apply Bool.eq_iff_iff.mpr
  simp [row,CNF.Clause.eval]

private theorem ties (A : Source n m) (p : Occ m) (y : Bits (sites n m)) :
    ((row A (.inr (.inl p))).eval y=true ∧ (row A (.inr (.inr (.inl p)))).eval y=true ∧
     (row A (.inr (.inr (.inr p)))).eval y=true) ↔
      y (clone n p)=y (origin A p) ∧ y (relay n p)=y (origin A p) := by
  cases a : y (origin A p) <;> cases c : y (clone n p) <;> cases h : y (relay n p) <;>
    simp [row,implication,CNF.Clause.eval,a,c,h]

theorem lift_accepts (A : Source n m) (x : Bits n) :
    (formula A).eval (lift A x)=true ↔ (original A).eval x=true := by
  rw [formula_iff,source_iff]
  constructor
  · intro yes i; exact (cloned_row A i x) ▸ yes (.inl i)
  · intro src t
    have pass (p : Occ m) := (ties A p (lift A x)).mpr (by simp [origin])
    rcases t with i|p|p|p
    · exact (cloned_row A i x).trans (src i)
    · exact (pass p).1
    · exact (pass p).2.1
    · exact (pass p).2.2

/-- Given a data assignment, there is exactly one possible setting of all
occurrence and relay sites in an accepting extension. -/
theorem extend_unique (A : Source n m) (y : Bits (sites n m)) (sat : (formula A).eval y=true) :
    y=lift A (project n m y) := by
  have all := (formula_iff A y).mp sat
  have copies (p : Occ m) := (ties A p y).mp ⟨all _,all _,all _⟩
  funext j
  obtain ⟨z,rfl⟩ := (siteIndex n m).surjective j
  rcases z with i|p|p
  · exact (lift_data A (project n m y) i).symm
  · exact (copies p).1.trans (lift_clone A (project n m y) p).symm
  · exact (copies p).2.trans (lift_relay A (project n m y) p).symm

theorem project_accepts (A : Source n m) (y : Bits (sites n m)) (sat : (formula A).eval y=true) :
    (original A).eval (project n m y)=true :=
  (lift_accepts A _).mp (((congrArg (CNF.eval · (formula A)) (extend_unique A y sat)).symm).trans sat)

def models (A : Source n m) :
    {x : Bits n // (original A).eval x=true} ≃ {y : Bits (sites n m) // (formula A).eval y=true} where
  toFun x := ⟨lift A x.val,(lift_accepts A x.val).mpr x.prop⟩
  invFun y := ⟨project n m y.val,project_accepts A y.val y.prop⟩
  left_inv _ := Subtype.ext (project_lift ..)
  right_inv y := Subtype.ext (extend_unique A y.val y.prop).symm

theorem sat_iff (A : Source n m) :
    (∃ y,(formula A).eval y=true) ↔ ∃ x,(original A).eval x=true :=
  ⟨fun ⟨y,ok⟩=>⟨_,project_accepts A y ok⟩,fun ⟨x,ok⟩=>⟨_,(lift_accepts A x).mpr ok⟩⟩

def ThreeSlots (F : Formula n) := ∀ c∈F,c.length=3

def source (F : Formula n) (slots : ThreeSlots F) : Source n F.length :=
  fun i j=>(F.get i).get ⟨j.val, by rw [slots _ (List.get_mem ..)]; exact j.isLt⟩

@[simp] theorem original_source (F : Formula n) (slots : ThreeSlots F) :
    original (source F slots)=F := by
  apply List.ext_getElem
  · simp [original]
  · intro i h k
    simp only [original,List.getElem_ofFn]
    apply List.ext_getElem
    · simpa using (slots _ (List.getElem_mem k)).symm
    · intros; rw [List.getElem_ofFn]; rfl

/-- Input rows may repeat names and may be tautologies. Every output occurrence
still receives a distinct private clone. -/
def encode (F : Formula n) (slots : ThreeSlots F) := formula (source F slots)

theorem encode_sat (F : Formula n) (slots : ThreeSlots F) :
    (∃ y,(encode F slots).eval y=true) ↔ ∃ x,F.eval x=true := by
  simpa [encode] using sat_iff (source F slots)

theorem lift_constant (A : Source n m) (bit : Bool) :
    lift A (fun _=>bit)=fun _=>bit := by
  funext j
  obtain ⟨s,rfl⟩ := (siteIndex n m).surjective j
  rcases s with i|p|p <;> simp [lift]

theorem encode_constant (F : Formula n) (slots : ThreeSlots F) (bit : Bool) :
    (encode F slots).eval (fun _=>bit)=F.eval (fun _=>bit) := by
  apply Bool.eq_iff_iff.mpr
  simpa only [lift_constant,original_source,encode] using
    (lift_accepts (source F slots) (fun _=>bit))

theorem encode_model_count (F : Formula n) (slots : ThreeSlots F) :
    Fintype.card {y : Bits (sites n F.length) // (encode F slots).eval y=true} =
    Fintype.card {x : Bits n // F.eval x=true} := by
  simpa [encode] using (Fintype.card_congr (models (source F slots))).symm

end PhysicalPnp.ClauseOccurrenceCycle
