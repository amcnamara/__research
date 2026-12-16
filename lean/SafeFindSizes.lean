import SafeFindArithmetic

namespace SafeFind.Strip
open Padding

def area (a : ℕ) := a*a
def sites (a : ℕ) := 2 * area a
def radix (a : ℕ) := bits (9*sites a)
def modulus (a : ℕ) := mask (9*sites a)

/-- Recover the parameters using only the width of the public formula. -/
def scale (h : ℕ) := ((List.range (h+1)).filter (fun i => total i == h)).headD 0

def grid (h : ℕ) := side (scale h)
def releases (h : ℕ) := bits (scale h - 1)

theorem scale_total (t : ℕ) : scale (total t) = t := by
  let l := (List.range (total t+1)).filter (fun i => total i == total t)
  have room := large t
  have mem : t ∈ l := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),beq_self_eq_true _⟩
  have head : l.headD 0 ∈ l := by cases e : l with
    | nil => simp [e] at mem
    | cons b w => simp
  have eq := beq_iff_eq.mp (List.mem_filter.mp head).2
  unfold total at eq
  have sq := Nat.mul_self_inj.mp (Nat.eq_of_mul_eq_mul_left (by decide : 0<2) eq)
  unfold side at sq
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0<16) sq

theorem radix_ok (a : ℕ) : 9*sites a < modulus a ∧ modulus a+1 = 2^radix a := by
  have := (bits_pow (9*sites a)).1
  unfold modulus mask radix
  omega

structure Layout (h a l : ℕ) : Prop where
  square : h = sites a
  pos : 0<a
  positive : 0<l
  along : 2*l ≤ a
  enough : 2*l * (235*(l-1)+1) ≤ h

theorem geometry {h t : ℕ} (pos : 0<t) (dim : h=total t) :
    Layout h (grid h) (releases h) := by
  subst h
  unfold releases grid
  rw [scale_total]
  have u : bits (t-1) ≤ t := (bits_le _).trans (by omega)
  refine ⟨rfl, by unfold side; omega, by unfold bits; omega, by unfold side; omega,?_⟩
  have big := Nat.mul_le_mul u (show 235*(bits (t-1)-1)+1 ≤ 235*t by omega)
  rw [Nat.mul_left_comm t 235 t] at big
  unfold total side
  rw [Nat.mul_assoc 2 (bits (t-1)), Nat.mul_mul_mul_comm 16 t 16 t]
  omega

theorem square_layout {p : Source} (shape : Shape p) :
    Layout p.1 (grid p.1) (releases p.1) := by
  obtain ⟨_,pos,e⟩ := shape.1
  exact geometry pos e

theorem Layout.fits {h a l : ℕ} (q : Layout h a l) : 2*l ≤ h :=
  q.enough.trans' (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem area.program {X : Type} [Wire X]
    {x1 : X → ℕ}
    (hx1 : Prog x1) :
    Prog (fun a => area (x1 a)) := by
  refine Prog.seq (g:=fun p : ℕ => area p) ?_ hx1
  unfold area
  find_prog

theorem sites.program {X : Type} [Wire X]
    {x1 : X → ℕ}
    (hx1 : Prog x1) :
    Prog (fun a => sites (x1 a)) := by
  refine Prog.seq (g:=fun p : ℕ => sites p) ?_ hx1
  unfold sites
  find_prog

theorem radix.program {X : Type} [Wire X]
    {x1 : X → ℕ}
    (hx1 : Prog x1) :
    Prog (fun a => radix (x1 a)) := by
  refine Prog.seq (g:=fun p : ℕ => radix p) ?_ hx1
  unfold radix
  find_prog

theorem modulus.program {X : Type} [Wire X]
    {x1 : X → ℕ}
    (hx1 : Prog x1) :
    Prog (fun a => modulus (x1 a)) := by
  refine Prog.seq (g:=fun p : ℕ => modulus p) ?_ hx1
  unfold modulus
  find_prog

theorem scale.program {X : Type} [Wire X]
    {x1 : X → ℕ}
    (hx1 : Prog x1) :
    Prog (fun a => scale (x1 a)) := by
  refine Prog.seq (g:=fun p : ℕ => scale p) ?_ hx1
  unfold scale
  find_prog

theorem grid.program {X : Type} [Wire X]
    {x1 : X → ℕ}
    (hx1 : Prog x1) :
    Prog (fun a => grid (x1 a)) := by
  refine Prog.seq (g:=fun p : ℕ => grid p) ?_ hx1
  unfold grid
  find_prog

theorem releases.program {X : Type} [Wire X]
    {x1 : X → ℕ}
    (hx1 : Prog x1) :
    Prog (fun a => releases (x1 a)) := by
  refine Prog.seq (g:=fun p : ℕ => releases p) ?_ hx1
  unfold releases
  find_prog

end SafeFind.Strip
