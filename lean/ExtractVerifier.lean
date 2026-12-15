import ExtractCircuit

/-! Local clauses characterize an accepting trace on exactly the original
input. Header pins are real clauses even when the gate list is empty. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

namespace Loop
open Schedule Source
variable {X Y : Type} {r : X → Env}

namespace Circuit
variable {v m : ℕ}

namespace Diagram

variable (D : Diagram v m)

def fitsRow (y : ℕ → Bit) (row : ℕ) :=
  ∃ i : Fin (spanSize v m), rule D.read row i.val (y i.val).val

theorem check_eq (w : Bits (spanSize v m)) (y : ℕ → Bit)
    (h : ∀ i, w i = y i.val) :
    verify (clauses _ D.encode) w = true ↔
      ∀ r : Fin (spanSize v m), D.fitsRow y r.val := by
  simp [verify,clauses,h,fitsRow,read]

theorem constants (y : ℕ → Bit) :
    (D.fitsRow y 0 ↔ y v = 0) ∧ (D.fitsRow y 1 ↔ y D.out.val = 1) := by
  have hv : v < spanSize v m := by unfold spanSize; omega
  have ho : D.out.val < spanSize v m := by
    have := D.out.isLt
    unfold dst at this
    unfold spanSize
    omega
  constructor
  · have H (i : Fin (spanSize v m)) :
        rule D.read 0 i.val (y i.val).val ↔ y i.val = 0 ∧ i.val = v := by
      simp [rule, (D.header i).1]
    simp_rw [fitsRow,H]
    exact ⟨fun ⟨i,h,e⟩ => e ▸ h,fun h => ⟨⟨v,hv⟩,h,rfl⟩⟩
  · have H (i : Fin (spanSize v m)) :
        rule D.read 1 i.val (y i.val).val ↔ y i.val = 1 ∧ i.val = D.out.val := by
      simp only [rule,(D.header i).2]
      have : ∀ b : Bit, b.val=1 ↔ b=1 := by
        intro b
        rcases cases_bit b with hb | hb <;> rw [hb] <;> decide
      simp [this]
    simp_rw [fitsRow,H]
    exact ⟨fun ⟨i,h,e⟩ => e ▸ h,fun h => ⟨⟨_,ho⟩,h,rfl⟩⟩

def row (t : ℕ) (a b : Bit) := base t + 2*a.val + b.val
theorem row_bound (t : Fin m) (a b : Bit) : row t.val a b < spanSize v m := by
  have := ZMod.val_lt a
  have := ZMod.val_lt b
  unfold row spanSize base
  omega

theorem row_form (t : ℕ) (a b : Bit) (i z : ℕ) :
    rule D.read (row t a b) i z ↔
      (¬t<m ∨
      (D.read (base t) i 0 = 1 ∧ ¬ z=a.val) ∨
      (D.read (base t) i 1 = 1 ∧ ¬ z=b.val) ∨
      (D.read (base t+1) i 0 = 1 ∧ z = D.read (base t+2+a.val) b.val 0)) := by
  have := ZMod.val_lt a
  have := ZMod.val_lt b
  have h : 2 ≤ row t a b := by unfold row base; omega
  have e : (row t a b - 2)/4 = t := by unfold row base; omega
  have f : (row t a b - 2)/2%2 = a.val := by unfold row base; omega
  have g : (row t a b - 2)%2 = b.val := by unfold row base; omega
  simp only [rule,show row t a b≠0 by omega,show row t a b≠1 by omega,
    not_lt_of_ge h,e,f,g,← show base t=2+4*t from rfl,D.enable]
  simp

end Diagram

namespace Diagram
variable (D : Diagram v m)

theorem same_bit (b a : Bit) : b.val = a.val ↔ b=a :=
  ⟨fun h => by rw [← ZMod.natCast_zmod_val b,h,ZMod.natCast_zmod_val],congrArg _⟩

theorem check_gate (y : ℕ → Bit) (t : Fin m) (a b : Bit) :
    D.fitsRow y (row t.val a b) ↔
      (y (D.left t).val ≠ a ∨ y (D.right t).val ≠ b ∨
        y (dst v t.val) = D.table t a b) := by
  have hd : dst v t.val < spanSize v m := by unfold dst spanSize; omega
  have hl : (D.left t).val < spanSize v m := (D.left t).isLt.trans hd
  have hr : (D.right t).val < spanSize v m := (D.right t).isLt.trans hd
  have H (i : Fin (spanSize v m)) :
      rule D.read (row t.val a b) i.val (y i.val).val ↔
      ((i.val = (D.left t).val ∧ y i.val ≠ a) ∨
       (i.val = (D.right t).val ∧ y i.val ≠ b) ∨
       (i.val = dst v t.val ∧ y i.val = D.table t a b)) := by
    simp only [D.row_form, (D.pins t i).1, (D.pins t i).2.1,
      (D.pins t i).2.2,D.truth,same_bit,t.isLt,not_true_eq_false,false_or,ne_eq]
  simp_rw [fitsRow,H]
  constructor
  · rintro ⟨i,⟨e,h⟩ | ⟨e,h⟩ | ⟨e,h⟩⟩
    · exact Or.inl (e ▸ h)
    · exact Or.inr (Or.inl (e ▸ h))
    · exact Or.inr (Or.inr (e ▸ h))
  · rintro (h|h|h)
    · exact ⟨⟨_,hl⟩,Or.inl ⟨rfl,h⟩⟩
    · exact ⟨⟨_,hr⟩,Or.inr (Or.inl ⟨rfl,h⟩)⟩
    · exact ⟨⟨_,hd⟩,Or.inr (Or.inr ⟨rfl,h⟩)⟩

theorem trace_iff (y : ℕ → Bit) :
    (∀ r : Fin (spanSize v m), D.fitsRow y r.val) ↔ D.sound y := by
  have h₀ : 0 < spanSize v m := by unfold spanSize; omega
  have h₁ : 1 < spanSize v m := by unfold spanSize; omega
  obtain ⟨hz,ho⟩ := D.constants y
  constructor
  · intro h
    refine ⟨hz.mp (h ⟨_,h₀⟩),ho.mp (h ⟨_,h₁⟩),?_⟩
    intro t
    have he := (D.check_gate y t (y (D.left t).val) (y (D.right t).val)).mp
      (h ⟨_,row_bound t _ _⟩)
    simpa using he
  · rintro ⟨h,h',hk⟩ r
    by_cases h2 : r.val < 2
    · rcases (show r.val=0 ∨ r.val=1 by omega) with e|e
      · rw [e]; exact hz.mpr h
      · rw [e]; exact ho.mpr h'
    let t := (r.val-2)/4
    let a : Bit := ((r.val-2)/2 : ℕ)
    let b : Bit := (r.val-2 : ℕ)
    have e : r.val = row t a b := by
      simp only [row,base,t,a,b,ZMod.val_natCast]
      omega
    rw [e]
    by_cases ht : t<m
    · let k : Fin m := ⟨t,ht⟩
      apply (D.check_gate y k a b).mpr
      by_cases hl : y (D.left k).val = a
      · by_cases hr : y (D.right k).val = b
        · exact Or.inr (Or.inr (by rw [← hl,← hr]; exact hk _))
        · exact Or.inr (Or.inl hr)
      · exact Or.inl hl
    · exact ⟨⟨0,h₀⟩,(D.row_form _ _ _ _ _).mpr (Or.inl ht)⟩

theorem extend {x : Bits v} (h : D.accept x) :
    verify (clauses _ D.encode) (D.output x) = true :=
  (D.check_eq (D.output x) (D.trace x m) (fun _ => rfl)).mpr <|
    (D.trace_iff _).mpr (D.sound_trace h)

def inputs (w : Bits (spanSize v m)) : Bits v := fun i =>
  w ⟨i.val,by unfold spanSize; omega⟩

theorem project {w : Bits (spanSize v m)} (h : verify (clauses _ D.encode) w = true) :
    D.accept (inputs w) := by
  have hc := (D.check_eq w (Layout.extend w) (by intro i; simp [Layout.extend])).mp h
  have he : inputs w = fun j : Fin v => Layout.extend w j.val := by
    funext i
    simp [inputs,Layout.extend,show i.val < spanSize v m by unfold spanSize; omega]
  rw [he]
  exact D.accept_of_sound ((D.trace_iff _).mp hc)

end Diagram
#print axioms Diagram.extend
#print axioms Diagram.project

end Circuit
end Loop
end
end PublicExtraction
