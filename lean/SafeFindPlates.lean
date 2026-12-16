import SafeFindBridge

/-! The ordinary signed body without the four-row pin pads.
A tap prescribes the rare bit of an actual upper short edge. -/
namespace SafeFind.Raw
open Print Strip TwoIndependentStripReadings
local instance : Neg F := ⟨fun x => 0-x⟩

def shell (k : ℕ) (s : Lineup) :=
  (List.range s.length).flatMap fun i => couple s.length k i (entry s i)

def peg (i : ℕ) (z : F) : Literal := Strip.up (108*i+54+9+3*(z+2).val)
def pins (i : ℕ) (s : Spec) := s.2.2.2.2.toList.map (peg i)
def pegs (s : Lineup) := (List.range s.length).flatMap fun i => pins i (entry s i)
def Marked (w : Word) (marks : List Literal) := ∀ m∈marks, bit w m.1=m.2
def Latch (s : Lineup) := 3≤s.length ∧ ∀ i, (i=0 ∨ i=2) → (entry s i).2.2.2.2=some 0

variable {s : Lineup} {w : Word} {k i b : ℕ} {z : F}

theorem parked (le : 18*b+10≤k) {rs : Matrix} (used : rs≠[]) :
    Latch (rows k b true rs) := by
  constructor
  · rw [row_length le]
    have := Nat.mul_le_mul_left (3*k) (List.length_pos_iff.mpr used)
    omega
  intro i hi
  cases rs with | nil => contradiction | cons r rs =>
  rcases hi with rfl|rfl <;> rfl

theorem plated (k : ℕ) (s : Lineup) (w : Word) : Holds w (shell k s) ↔
    ∀ i, i<s.length → Holds w (couple s.length k i (entry s i)) := by
  simp only [shell,Holds,List.forall_mem_flatMap,List.mem_range]

theorem anchored (s : Lineup) (w : Word) : Marked w (pegs s) ↔
    ∀ i, i<s.length → ∀ z, (entry s i).2.2.2.2=some z → bit w (peg i z).1=true := by
  simp only [pegs,Marked,pins,List.forall_mem_flatMap,List.mem_range,List.forall_mem_map,
    Option.mem_toList,Option.mem_def,peg,Strip.up]

theorem tap_iff (h : Corrected w i) (z : F) : bit w (peg i z).1=true ↔ out w i=z := by
  have eq : bit w (peg i z).1 =
      (if z+2==0 then (fan w (108*i+54+9)).1 else if z+2==1 then
        (fan w (108*i+54+9)).2.1 else (fan w (108*i+54+9)).2.2) := by
    unfold peg Strip.up
    dsimp only
    generalize z+2 = v
    rcases (show ∀ v:F, v=0 ∨ v=1 ∨ v=2 by decide) v with rfl|rfl|rfl <;> rfl
  rw [eq,h.2.2]
  exact (show ∀ a b : F, (if b+2==0 then (unit (a+2)).1 else if b+2==1 then
    (unit (a+2)).2.1 else (unit (a+2)).2.2)=true ↔ a=b by decide) _ _

theorem fixed (h : ∀ i<s.length, Corrected w i) :
    Marked w (pegs s) ↔ ∀ i<s.length, Fits (entry s i) (out w i) := by
  rw [anchored]
  exact ⟨fun g i hi z hz => (tap_iff (h i hi) z).mp (g i hi z hz),
    fun g i hi z hz => (tap_iff (h i hi) z).mpr (g i hi z hz)⟩

theorem junction (le : k≤s.length) (latch : Latch s) (len : w.length=108*s.length) :
    Holds w (shell k s) ∧ Marked w (pegs s) ↔ Routed k s w := by
  rw [plated]
  have three := latch.1
  have iff (h : ∀ i<s.length, Corrected w i)
      (ok : ∀ i<s.length, Fits (entry s i) (out w i)) {i} (hi : i<s.length) :=
    connectors (s:=entry s i) hi le three len h
      (ok 0 (by omega) 0 (latch.2 _ (.inl rfl))) (ok 2 (by omega) 0 (latch.2 _ (.inr rfl)))
  constructor
  · rintro ⟨test,pin⟩
    have h := fun i hi => direct_outputs (test i hi)
    have lock := (fixed h).mp pin
    exact ⟨len,fun i hi => ⟨lock i hi,(iff h lock hi).mp (test i hi)⟩⟩
  · intro path
    have h := fun i hi => column_outputs (path.2 i hi).2
    have lock := fun i hi => (path.2 i hi).1
    exact ⟨fun i hi => (iff h lock hi).mpr (path.2 i hi).2,(fixed h).mpr lock⟩

theorem body_iff (le : 18*b+10≤k) {rs : Matrix} (used : rs≠[]) :
    Body k b rs w ↔ w.length=108*(rows k b true rs).length ∧
      Holds w (shell k (rows k b true rs)) ∧ Marked w (pegs (rows k b true rs)) := by
  have bound : k ≤ (rows k b true rs).length := by
    rw [row_length le]
    have := Nat.mul_le_mul_left (3*k) (List.length_pos_iff.mpr used)
    omega
  rw [←routing le used]
  exact ⟨fun ok => ⟨ok.1,(junction bound (parked le used) ok.1).mpr ok⟩,
    fun ok => (junction bound (parked le used) ok.1).mp ok.2⟩

#print axioms body_iff
end SafeFind.Raw
