import PhysicalPnp.ClauseSyndromeTransversal
import PhysicalPnp.ClauseSyndromeIndependentWork

/-! Thin the support of any coefficient word by solving on just its selected
columns. Every surviving nonempty subset has nonzero XOR. The dependence test
on a forbidden block can consequently remove it from an existence search. -/
namespace PhysicalPnp.ClauseSyndrome.ThinLabels

open scoped symmDiff
open Independent (mix head tail Free)
open Fiber (prependBit)

def columnsOn : (xs : List (Signal r)) → Signal xs.length → List (Signal r)
  | [],_=>[]
  | a::xs,u=>
    let rest := columnsOn xs (tail u)
    if head u then a::rest else rest

theorem subset_split (u v : Signal (n+1)) :
    u⊆v ↔ (head u=true → head v=true) ∧ tail u⊆tail v := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · simpa only [Independent.head,decide_eq_true_eq] using (fun hi=>h (a:=0) hi)
    · intro i hi
      exact (Independent.mem_tail ..).mpr (h ((Independent.mem_tail ..).mp hi))
  · rintro ⟨h,t⟩ i
    refine Fin.cases ?_ (fun j hj=>?_) i
    · simpa [Independent.head] using h
    · exact (Independent.mem_tail ..).mp (t ((Independent.mem_tail ..).mpr hj))

@[simp] private theorem mix_prefix (a : Signal r) (xs : List (Signal r)) (b : Bool) (v : Signal xs.length) :
    mix (a::xs) (prependBit b v)=(if b then a ∆ mix xs v else mix xs v) := by simp [mix]

theorem range_on (xs : List (Signal r)) (u : Signal xs.length) (t : Signal r) :
    t∈span (columnsOn xs u) ↔ ∃v⊆u,mix xs v=t := by
  induction xs generalizing t with
  | nil =>
    change t∈({∅} : Finset (Signal r)) ↔ ∃ v⊆u,(∅ : Signal r)=t
    rw [Finset.mem_singleton]
    exact ⟨fun v=>⟨∅,Finset.empty_subset _,v.symm⟩,fun ⟨_,_,h⟩=>h.symm⟩
  | cons a xs ih =>
    have sub (b : Bool) (v : Signal xs.length) (h : b=true → head u=true) (s : v⊆tail u) :
        prependBit b v⊆u := (subset_split ..).mpr (by simpa using And.intro h s)
    constructor
    · intro live
      cases h : head u with
      | false =>
        obtain ⟨v,s,hit⟩ := (ih (tail u) t).mp (by simpa [columnsOn,h] using live)
        exact ⟨prependBit false v,sub false v (by simp) s,by simpa using hit⟩
      | true =>
        simp only [columnsOn,h,if_pos rfl,if_true,mem_span_cons] at live
        rcases live with off|on_
        · obtain ⟨v,s,hit⟩ := (ih (tail u) t).mp off
          exact ⟨prependBit false v,sub false v (by simp) s,by simpa using hit⟩
        · obtain ⟨v,s,hit⟩ := (ih (tail u) (a ∆ t)).mp on_
          exact ⟨prependBit true v,sub true v (fun _=>h) s,by simp [hit]⟩
    · rintro ⟨v,sub,hit⟩
      obtain ⟨h,s⟩ := (subset_split ..).mp sub
      have live := (ih (tail u) (mix xs (tail v))).mpr ⟨_,s,rfl⟩
      cases b : head v with
      | false =>
        simp only [mix,b,Bool.false_eq_true,if_false] at hit
        subst t
        cases q : head u
        · simpa [columnsOn,q] using live
        · simpa [columnsOn,q] using sub_span a _ live
      | true =>
        simp only [mix,b,if_true] at hit
        rw [columnsOn,h b,if_pos rfl,mem_span_cons,←hit]
        exact Or.inr (by simpa using live)

def NoZero (xs : List (Signal r)) (u : Signal xs.length) :=
  ∀v⊆u,mix xs v=∅ → v=∅

private theorem split_nozero (a : Signal r) (xs : List (Signal r)) (u : Signal (xs.length+1)) :
    NoZero (a::xs) u ↔ (head u=true → a∉span (columnsOn xs (tail u))) ∧ NoZero xs (tail u) := by
  constructor
  · intro nz
    constructor
    · intro on_ live
      obtain ⟨v,s,hit⟩ := (range_on ..).mp live
      have eq := nz (prependBit true v) ((subset_split ..).mpr (by simp [on_,s])) (by simp [hit])
      simpa using congrArg head eq
    · intro v s hit
      have eq := nz (prependBit false v) ((subset_split ..).mpr (by simp [s])) (by simp [hit])
      simpa using congrArg tail eq
  · rintro ⟨necessary,rest⟩ v sub zero
    obtain ⟨hs,ts⟩ := (subset_split ..).mp sub
    cases h : head v with
    | false =>
      apply Fiber.separate
      · simpa using h
      · apply (rest (tail v) ts _).trans (Independent.tail_empty.symm)
        simpa [mix,h] using zero
    | true =>
      have eq : mix xs (tail v)=a := by
        simpa [mix,h] using congrArg (fun t : Signal r => a ∆ t) zero
      exact (necessary (hs h) ((range_on ..).mpr ⟨_,ts,eq⟩)).elim

theorem free_iff (xs : List (Signal r)) (u : Signal xs.length) :
    Free (columnsOn xs u) ↔ NoZero xs u := by
  induction xs with
  | nil =>
    refine ⟨fun _ v _ _=>?_,fun _=>trivial⟩
    ext i; exact Fin.elim0 i
  | cons a xs ih =>
    rw [split_nozero]
    cases h : head u <;> simp [columnsOn,h,Free,ih]

/-- Gaussian detection on the actual list of columns requested by C.
Repeated equal labels and a single zero label both produce dependencies. -/
def dependentBlock (xs : List (Signal r)) (C : Signal xs.length) : Bool :=
  !Independent.check (columnsOn xs C)

theorem dependent_iff (xs : List (Signal r)) (C : Signal xs.length) :
    dependentBlock xs C=true ↔ ∃v⊆C,v≠∅ ∧ mix xs v=∅ := by
  rw [dependentBlock,Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · intro no
    by_contra! h
    apply no
    apply (Independent.check_iff _).mpr ∘ (free_iff ..).mpr
    intro v sub hit
    by_contra ne
    exact h v sub ne hit
  · rintro ⟨v,s,ne,hit⟩ ok
    exact ne (((free_iff ..).mp ((Independent.check_iff _).mp ok)) v s hit)

@[simp] theorem columns_length (xs : List (Signal r)) (u : Signal xs.length) :
    (columnsOn xs u).length=u.card := by
  induction xs with
  | nil =>
    have eq : u=∅ := by ext i; exact Fin.elim0 i
    simp [columnsOn,eq]
  | cons a xs ih =>
    have card := congrArg Finset.card (Fiber.rebuild u)
    cases h : head u <;>
      simpa [columnsOn,h,ih,Fiber.prependBit,Finset.card_insert_of_not_mem,Finset.mem_map,Fin.succ_ne_zero]
        using card

private theorem check_rank (xs : List (Signal r)) : Independent.check xs=true ↔ Fiber.rank xs=xs.length := by
  induction xs with
  | nil => simp [Independent.check,Fiber.rank]
  | cons a xs ih =>
    have le := Fiber.rank_excess xs
    cases h : gauss xs a with
    | false=>simp [Independent.check,Fiber.rank,h,ih]
    | true=>simp [Independent.check,Fiber.rank,h]; omega

theorem rank_test (xs : List (Signal r)) (C : Signal xs.length) :
    dependentBlock xs C=true ↔ Fiber.rank (columnsOn xs C)<C.card := by
  have le := Fiber.rank_excess (columnsOn xs C)
  rw [columns_length] at le
  rw [dependentBlock,Bool.not_eq_true',Bool.eq_false_iff]
  change (¬ Independent.check (columnsOn xs C)=true) ↔ _
  rw [check_rank,columns_length]
  omega

end PhysicalPnp.ClauseSyndrome.ThinLabels
