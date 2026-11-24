import PhysicalPnp.FixedProgramBatch
import Mathlib.Logic.Equiv.Fin.Basic

/-! The public program scans all triples. The four-dimensional truth table
itself is Boolean data, alongside raw marks, the loader, and the readout.
The same addressed program works for every table of the stated shape. -/
namespace PhysicalPnp.FixedProgram.Table

open PhysicalPnp.FixedProgram

abbrev Spot (k n : ℕ) := Fin n × Fin k
abbrev Triple (k : ℕ) := Fin k × Fin k × Fin k
abbrev Name (k n : ℕ) := Fin 1 ⊕ (Fin k ⊕ ((Fin 2 × Fin 4 × Fin k) ⊕
  ((Fin n × Fin 4) ⊕ ((Triple k × Fin k) ⊕ (Fin 2 × Spot k n)))))

def output : Name k n := .inl 0
def readBit (s : Fin k) : Name k n := .inr (.inl s)
def loadBit (o : Fin 2) (m : Fin 4) (s : Fin k) : Name k n := .inr (.inr (.inl (o,m,s)))
def markBit (j : Fin n) (m : Fin 4) : Name k n := .inr (.inr (.inr (.inl (j,m))))
def tableBit (abc : Triple k) (s : Fin k) : Name k n := .inr (.inr (.inr (.inr (.inl (abc,s)))))
def row (page : Fin 2) (p : Spot k n) : Name k n := .inr (.inr (.inr (.inr (.inr (page,p)))))
def page (b : Fin 2) : Spot k n ↪ Name k n := ⟨row b,fun _ _ eq=>by simpa [row] using eq⟩

private abbrev atom (n : ℕ) := Equiv.refl (Fin n)
private def pair (a : A ≃ Fin i) (b : B ≃ Fin j) : (A × B) ≃ Fin (i*j) :=
  (Equiv.prodCongr a b).trans finProdFinEquiv
private def either (a : A ≃ Fin i) (b : B ≃ Fin j) : (A ⊕ B) ≃ Fin (i+j) :=
  (Equiv.sumCongr a b).trans finSumFinEquiv

def triples (k : ℕ) := pair (atom k) (pair (atom k) (atom k))
def spots (k n : ℕ) := pair (atom n) (atom k)

def size (k n : ℕ) := 1+(k+(2*(4*k)+(n*4+((k*(k*k))*k+2*(n*k)))))

/-- Numbering uses fixed sums and products of the numeric indices. -/
def index (k n : ℕ) : Name k n ≃ Fin (size k n) :=
  either (atom 1) (either (atom k) (either (pair (atom 2) (pair (atom 4) (atom k)))
    (either (pair (atom n) (atom 4)) (either (pair (triples k) (atom k))
      (pair (atom 2) (spots k n))))))

instance (k n : ℕ) : DecidableEq (Name k n) := fun a b =>
  if h : index k n a=index k n b then isTrue ((index k n).injective h)
  else isFalse (fun eq=>h (congrArg (index k n) eq))

def address (k n : ℕ) : Name k n ↪ ℕ :=
  (index k n).toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩

theorem address_bound (p : Name k n) : address k n p≤size k n := (index k n p).isLt.le

theorem output_zero (k n : ℕ) : address k n output=0 := rfl

def enum (e : A ≃ Fin h) := List.ofFn e.symm

@[simp] theorem mem_enum (e : A ≃ Fin h) (a : A) : a∈enum e :=
  List.mem_ofFn.mpr ⟨e a,e.symm_apply_apply _⟩

@[simp] theorem length_enum (e : A ≃ Fin h) : (enum e).length=h := List.length_ofFn

def trial (left right : Fin n→Fin n) (p : Spot k n) (abc : Triple k) : List (Name k n) :=
  [row 0 (left p.1,abc.1),row 0 (p.1,abc.2.1),row 0 (right p.1,abc.2.2),tableBit abc p.2]

def terms (left right : Fin n→Fin n) (p : Spot k n) :=
  (enum (triples k)).map (trial left right p)

def copyTerms (p : Spot k n) : List (List (Name k n)) := [[row 1 p]]

def round (k : ℕ) (left right : Fin n→Fin n) : List (Access (Name k n)) :=
  batch (page 1) (terms left right) (enum (spots k n)) ++
  batch (page 0) copyTerms (enum (spots k n))

def nextState (R : Rule (Fin k)) (left right : Fin n→Fin n) (u : Fin n→Fin k) (j : Fin n) :=
  R (u (left j)) (u j) (u (right j))

structure Loaded (R : Rule (Fin k)) (u : Fin n → Fin k) (mem : Name k n→Bool) : Prop where
  table : ∀abc s, mem (tableBit abc s)=decide (R abc.1 abc.2.1 abc.2.2=s)
  states : ∀p,mem (row 0 p)=decide (p.2=u p.1)

private theorem trial_pass (R : Rule (Fin k)) (left right : Fin n→Fin n) (u : Fin n→Fin k)
    (mem : Name k n→Bool) (loaded : Loaded R u mem) (p : Spot k n) (abc : Triple k) :
    (trial left right p abc).all mem=true ↔
    abc.1=u (left p.1) ∧ abc.2.1=u p.1 ∧ abc.2.2=u (right p.1) ∧ R abc.1 abc.2.1 abc.2.2=p.2 := by
  simp [trial,loaded.states,loaded.table]

theorem terms_value (R : Rule (Fin k)) (left right : Fin n→Fin n) (u : Fin n→Fin k)
    (mem : Name k n→Bool) (h : Loaded R u mem) (p : Spot k n) :
    (terms left right p).any (fun arm=>arm.all mem)=decide (p.2=nextState R left right u p.1) := by
  apply Bool.eq_iff_iff.mpr
  rw [terms,List.any_map,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a,b,c⟩,_,pass⟩
    obtain ⟨ha,hb,hc,out⟩:= (trial_pass R left right u mem h p (a,b,c)).mp pass
    change a=u (left p.1) at ha
    change b=u p.1 at hb
    change c=u (right p.1) at hc
    subst a; subst b; subst c
    exact out.symm
  · intro yes
    let abc : Triple k := (u (left p.1),u p.1,u (right p.1))
    exact ⟨abc,mem_enum _ _,(trial_pass R left right u mem h p abc).mpr ⟨rfl,rfl,rfl,yes.symm⟩⟩

private theorem fresh_next (left right : Fin n→Fin n) (i j : Spot k n) (arm : List (Name k n))
    (h : arm∈terms left right i) : page 1 j∉arm := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  simp [trial,page,row,tableBit]

private theorem fresh_old (i j : Spot k n) (arm : List (Name k n)) (h : arm∈copyTerms i) :
    page 0 j∉arm := by
  simp only [copyTerms,List.mem_singleton] at h
  subst arm
  simp [page,row]

/-- The rule can vary arbitrarily in the original table cells. Every
other program/observation bit survives the physical refresh. -/
theorem round_result (R : Rule (Fin k)) (left right : Fin n→Fin n) (u : Fin n→Fin k)
    (b : Bank (Name k n)) (h : Loaded R u b.mem) :
    let after := (evaluate (round k left right) b).mem
    Loaded R (nextState R left right u) after ∧
      ∀i,(∀j,i≠row 0 j) → (∀j,i≠row 1 j) → after i=b.mem i := by
  let mid := evaluate (batch (page 1) (terms left right) (enum (spots k n))) b
  have first := batch_result (page 1) (terms left right) (enum (spots k n)) (fresh_next left right) b
  have second := batch_result (page 0) copyTerms (enum (spots k n)) fresh_old mid
  have keep (i : Name k n) (old : ∀j,i≠row 0 j) (new_ : ∀j,i≠row 1 j) :
      (evaluate (round k left right) b).mem i=b.mem i := by
    rw [round,evaluate_append]
    exact (second.2 i (fun j _=>old j)).trans (first.2 i (fun j _=>new_ j))
  refine ⟨⟨fun abc s => (keep _ (by simp [row,tableBit]) (by simp [row,tableBit])).trans (h.table abc s),
    fun p=>?_⟩,keep⟩
  have copy := second.1 p (mem_enum _ _)
  have step := (first.1 p (mem_enum _ _)).trans (terms_value R left right u b.mem h p)
  rw [round,evaluate_append]
  exact copy.trans (by simpa [copyTerms,mid,page] using step)

def roundCost (k n : ℕ) := (8+7*(k*(k*k)))*(n*k)

theorem round_cost (k : ℕ) (left right : Fin n→Fin n) :
    (round k left right).length ≤ roundCost k n := by
  have work := batch_bound (page 1) (terms left right) (enum (spots k n)) 4 (k*(k*k))
    (by intro i _ a ha; obtain ⟨_,_,rfl⟩:=List.mem_map.mp ha; rfl)
    (by intro i _; simp [terms])
  have copies := batch_bound (page 0) (@copyTerms k n) (enum (spots k n)) 1 1
    (by intro i _ a ha; simp only [copyTerms,List.mem_singleton] at ha; subst a; exact le_rfl)
    (by intro _ _; exact le_rfl)
  rw [round,List.length_append]
  simp only [length_enum] at work copies
  unfold roundCost
  exact (Nat.add_le_add work copies).trans_eq (by ring)

end PhysicalPnp.FixedProgram.Table
