import ExtractPowers

/-! Read the two allowed trials directly as extensions of a *single*
uniform pin string. Feasibility asks for a source word, each selected
affine equality and the supplied answer equation. No feasibility check
occurs in the caller. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false


namespace Loop.Print
open Schedule Source

variable {n : ℕ}

def withBit (a : Bits (answer n)) (b : Bit) (i : ℕ) : Bit :=
  if h : i < answer n then a ⟨i,h⟩ else if i = answer n then b else 0

def public (F : Form (Fin n)) (a : Bits (answer n)) : Machine.Bus :=
  Machine.restrict (width n) fun d i j k =>
    if j=0 ∧ k=0 then
      if d.val=0 then mark (i<n)
      else if d.val=1 then activation F i
      else if d.val=2 then withBit a 0 i
      else if d.val=3 then withBit a 1 i
      else 0
    else 0

variable (F : Form (Fin n)) (E : Tag) (s : History n) (h : Mask n) (z : Bit)

theorem trial_complete (b : Bit) (i : ℕ) :
    withBit (n := n) (pins F (s,h,z)) b i = trial (question F s h z) b i := by
  let P := question F s h z
  change _ = trial P b i
  by_cases hi : i < answer n
  · rw [withBit,dif_pos hi,trial_pin P b hi]
    rfl
  rw [withBit,dif_neg hi]
  by_cases he : i = answer n
  · subst i; rw [if_pos rfl]; exact (trial_answer P b).symm
  have gt : answer P.N < i := show answer n < i by omega
  have h₁ : w P.N ≤ 2*w P.N := by omega
  have h₂ : 2*w P.N ≤ maskBase P.N := Nat.le_add_right _ _
  have h₃ : maskBase P.N ≤ lastPin P.N := Nat.le_add_right _ _
  have h₄ : lastPin P.N < i := (Nat.lt_succ_self _).trans gt
  rw [if_neg he]
  simp [trial,line,gt.ne',not_lt.mpr (h₁.trans (h₂.trans (h₃.trans h₄.le))),
    not_lt.mpr (h₂.trans (h₃.trans h₄.le)),not_lt.mpr (h₃.trans h₄.le),
    not_lt.mpr h₄.le,h₄.ne']

theorem same_bus :
    public F (pins F (s,h,z)) = serial (question F s h z) := by
  unfold public serial data
  apply congrArg (Machine.restrict (width n))
  funext d i j k
  simp only [trial_complete]
  rfl

def permitted (a : Bits (answer n)) (b : Bit) : Prop :=
  ∃ t : Draw n, pins F t = a ∧ ∃ x : Bits n, Models F x ∧
    (∀ i : Fin (q n - 1),
      i.val < (if t.1.1.2.val < 4 then 0 else t.1.1.1.val) →
      t.1.2.1 i + (∑ j, x j * t.1.2.2 j i) = 0) ∧
    b = t.2.2 + inner t.2.1 (E.label n x)

theorem inside (x : Bits n) :
    x ∈ bucket (solutions F) s ↔ Models F x ∧
      (∀ i : Fin (q n - 1), i.val < PublicExtraction.width s.1 →
        s.2.1 i + (∑ j, x j * s.2.2 j i) = 0) := by
  rw [bucket,bag,mem_filter,mem_solutions]
  apply and_congr_right
  intro _
  constructor
  · intro he i hi
    exact congrFun he ⟨i.val,hi⟩
  · intro he
    funext i
    exact he (Fin.castLE (width_le s.1) i) i.isLt

theorem available (b : Bit) :
    permitted F E (pins F (s,h,z)) b ↔
      ∃ x ∈ bucket (solutions F) s, b = z + inner h (E.label n x) := by
  constructor
  · rintro ⟨t,he,x,hx,hr,hb⟩
    obtain rfl := pin_inj F he
    exact ⟨x,(inside F s x).mpr ⟨hx,hr⟩,hb⟩
  · rintro ⟨x,hx,hb⟩
    exact ⟨(s,h,z),rfl,x,((inside F s x).mp hx).1,((inside F s x).mp hx).2,hb⟩

theorem forced_trial : (∃! b, permitted F E (pins F (s,h,z)) b) ↔
    Forced (E.label n) (bucket (solutions F) s) h := by
  constructor
  · rintro ⟨b,hb,hu⟩
    obtain ⟨x,hx,_⟩ := (available F E s h z b).mp hb
    have eq (y : Bits n) (hy : y ∈ bucket (solutions F) s) :
        z + inner h (E.label n y) = b :=
      hu _ ((available F E s h z _).mpr ⟨y,hy,rfl⟩)
    have hn : (bucket (solutions F) s).Nonempty := ⟨x,hx⟩
    refine ⟨hn,fun y hy => ?_⟩
    rw [vote,dif_pos hn]
    exact add_left_cancel ((eq y hy).trans (eq _ hn.choose_spec).symm)
  · intro f
    obtain ⟨x,hx⟩ := f.1
    refine ⟨_,(available F E s h z _).mpr ⟨x,hx,rfl⟩,?_⟩
    intro b hb
    obtain ⟨y,hy,rfl⟩ := (available F E s h z b).mp hb
    rw [f.2 y hy,f.2 x hx]

#print axioms same_bus
#print axioms forced_trial

end Loop.Print
end
end PublicExtraction
