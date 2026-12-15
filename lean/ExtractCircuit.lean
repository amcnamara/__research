import ExtractAdapter

/-! A straight-line verifier with arbitrary binary truth tables, repeated
parents, a public zero wire, any output and no positive lower bound on
the number of inputs or gates. The semantic trace is used only in proofs. -/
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

def spanSize (v m : ℕ) := 2 + 4*m + v

def dst (v t : ℕ) := v + 1 + t
def base (t : ℕ) := 2 + 4*t

structure Diagram (v m : ℕ) where
  left : ∀ t : Fin m, Fin (dst v t.val)
  right : ∀ t : Fin m, Fin (dst v t.val)
  table : Fin m → Bit → Bit → Bit
  out : Fin (dst v m)

namespace Diagram
variable (D : Diagram v m)

def trace (x : Bits v) : ℕ → ℕ → Bit
  | 0 => fun i => if hi : i < v then x ⟨i,hi⟩ else 0
  | t+1 =>
    let a := trace x t
    if ht : t < m then
      let k : Fin m := ⟨t,ht⟩
      fun i => if i = dst v t then D.table k (a (D.left k).val) (a (D.right k).val)
        else a i
    else a

def accept (x : Bits v) := D.trace x m D.out.val = 1

def output (x : Bits v) : Bits (spanSize v m) := fun i => D.trace x m i.val

def sound (y : ℕ → Bit) : Prop :=
  y v = 0 ∧ y D.out.val = 1 ∧
    ∀ t : Fin m, y (dst v t.val) = D.table t (y (D.left t).val) (y (D.right t).val)

theorem frozen (x : Bits v) {k t i : ℕ} (ht : k ≤ t) (hi : i < dst v k) :
    D.trace x t i = D.trace x k i := by
  induction t,ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    have hv : i ≠ dst v t := by unfold dst at *; omega
    rw [trace]
    split <;> simp [hv,ih]

theorem sound_trace {x : Bits v} (h : D.accept x) : D.sound (D.trace x m) := by
  refine ⟨?_,h,?_⟩
  · rw [D.frozen x (Nat.zero_le m) (by unfold dst; omega)]
    simp [trace]
  · intro t
    rw [D.frozen x (Nat.succ_le_of_lt t.isLt) (by unfold dst; omega),
      D.frozen x t.isLt.le (D.left t).isLt,D.frozen x t.isLt.le (D.right t).isLt]
    rw [trace]
    simp [t.isLt]

theorem reproduce {y : ℕ → Bit} (h : D.sound y) (t : ℕ) (ht : t ≤ m)
    (i : ℕ) (hi : i < dst v t) :
    D.trace (fun j => y j.val) t i = y i := by
  induction t generalizing i with
  | zero =>
    simp only [trace]
    split
    · rfl
    · have : i=v := by unfold dst at hi; omega
      rw [this,h.1]
  | succ t ih =>
    let k : Fin m := ⟨t,ht⟩
    rw [trace,dif_pos (show t<m from ht)]
    by_cases he : i = dst v t
    · subst i
      dsimp only
      rw [if_pos rfl,ih (by omega) _ (D.left k).isLt,ih (by omega) _ (D.right k).isLt]
      exact (h.2.2 k).symm
    · dsimp only
      rw [if_neg he]
      exact ih (by omega) i (by unfold dst at *; omega)

theorem accept_of_sound {y : ℕ → Bit} (h : D.sound y) :
    D.accept (fun j => y j.val) :=
  (D.reproduce h m le_rfl _ D.out.isLt).trans h.2.1

end Diagram
#print axioms Diagram.accept_of_sound

namespace Diagram
variable (D : Diagram v m)

/-- First row gives the end of the inputs and the output register.
Four rows per gate give its two arguments, destination and four truth bits.
Unused addresses read zero. -/
def raw (row i : ℕ) (z : Bit) : Bool :=
  if row=0 then decide (i = if z=0 then v else D.out.val)
  else if row<2 then false
  else if ht : (row-2)/4 < m then
    let t := (⟨(row-2)/4,ht⟩ : Fin m)
    let j := (row-2)%4
    if j=0 then decide (i = if z=0 then (D.left t).val else (D.right t).val)
    else if j=1 then decide (i = if z=0 then dst v t.val else 0)
    else decide (z=0 ∧ i<2 ∧ D.table t (j-2 : ℕ) i = 1)
  else false

def encode : CNF (spanSize v m) := fun row i => D.raw row.val i.val

abbrev read := probe D.encode

theorem read_raw {r i : ℕ} (hr : r < spanSize v m) (hi : i < spanSize v m)
    (z : ℕ) : D.read r i z = (D.raw r i z).toNat := by
  simp [read,probe,Env.query,Env.init,hr,hi,encode]

theorem header (i : Fin (spanSize v m)) :
    (D.read 0 i.val 0 = 1 ↔ i.val = v) ∧ (D.read 0 i.val 1 = 1 ↔ i.val = D.out.val) := by
  simp [D.read_raw (by unfold spanSize; omega : 0 < spanSize v m) i.isLt,raw]

theorem enable (t : ℕ) : D.read (base t+1) 0 1 = 1 ↔ t<m := by
  have h : 0 < spanSize v m := by unfold spanSize; omega
  by_cases hr : base t+1 < spanSize v m
  · rw [D.read_raw hr h]
    have e : (base t+1-2)/4 = t := by unfold base; omega
    have g : (base t+1-2)%4 = 1 := by unfold base; omega
    have h0 : base t+1 ≠ 0 := by omega
    have h2 : ¬ base t+1 < 2 := by unfold base; omega
    simp only [raw,h0,h2,e,g,if_false]
    by_cases h' : t<m <;> simp [h']
  · have hh : ¬t<m := by unfold base spanSize at hr; omega
    simp [hh,read,probe,Env.query,Env.init,hr]

theorem pins (t : Fin m) (i : Fin (spanSize v m)) :
    (D.read (base t.val) i.val 0 = 1 ↔ i.val = (D.left t).val) ∧
    (D.read (base t.val) i.val 1 = 1 ↔ i.val = (D.right t).val) ∧
    (D.read (base t.val+1) i.val 0 = 1 ↔ i.val = dst v t.val) := by
  have h : base t.val+1 < spanSize v m := by unfold base spanSize; omega
  have e : (base t.val+1-2)/4 = t.val := by unfold base; omega
  have g : (base t.val+1-2)%4 = 1 := by unfold base; omega
  have e' : (base t.val-2)/4 = t.val := by unfold base; omega
  have g' : (base t.val-2)%4 = 0 := by unfold base; omega
  have s : 2 ≤ base t.val := by unfold base; omega
  simp only [D.read_raw h i.isLt,D.read_raw (by omega : base t.val < spanSize v m) i.isLt,
    raw,e,g,e',g',ne_of_gt (by omega : 0 < base t.val),not_lt_of_ge s,
    not_lt_of_ge (by omega : 2 ≤ base t.val + 1),t.isLt,dif_pos,if_false,if_true,
    show base t.val+1 ≠ 0 by omega]
  simp
  have et : ∀ h, (⟨(base t.val - 2)/4,h⟩ : Fin m) = t := fun _ => Fin.ext e'
  constructor
  · exact iff_of_eq (congrArg (fun k => i.val = (D.left k).val) (et (by omega)))
  · exact iff_of_eq (congrArg (fun k => i.val = (D.right k).val) (et (by omega)))

theorem truth (t : Fin m) (a b : Bit) :
    D.read (base t.val+2+a.val) b.val 0 = (D.table t a b).val := by
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  have h : base t.val+2+a.val < spanSize v m := by unfold base spanSize; omega
  have e : (base t.val+2+a.val-2)/4 = t.val := by unfold base; omega
  have g : (base t.val+2+a.val-2)%4 = 2+a.val := by unfold base; omega
  rw [D.read_raw h (by unfold spanSize; omega)]
  simp [raw,not_lt_of_ge (by omega : 2 ≤ base t.val+2+a.val),
    ne_of_gt (by omega : 0 < base t.val+2+a.val),e,g,show 2+a.val≠0 by omega,
    show 2+a.val≠1 by omega,t.isLt,hb,ZMod.natCast_zmod_val]
  rcases cases_bit (D.table t a b) with h' | h' <;> simp [h']
  rfl

end Diagram
#print axioms Diagram.truth

end Circuit
end Loop
end
end PublicExtraction
