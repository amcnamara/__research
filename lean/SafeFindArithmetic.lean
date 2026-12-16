import SafeFindOriginal
import Mathlib.Data.Nat.Log

/-! Integer operations for the release strip. The doubling loop clips
before any exponential-sized unary word can be allocated. -/
namespace SafeFind

variable {X : Type} [Wire X]

theorem Prog.pointwise {Y : Type} [Wire Y] {f g : X → Y}
    (h : Prog f) (he : ∀ a, f a = g a) : Prog g := funext he ▸ h

namespace Strip

theorem counted (n m : ℕ) (f : ℕ → Bool)
    (h : ∀ i, f i = true ↔ i < m) :
    ((List.range n).filter f).length = min m n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.filter_append,List.length_append,ih,List.filter_cons]
    split
    · next ht => have := (h n).mp ht; simp; omega
    · next hf => have := mt (h n).mpr hf; simp; omega

def quot (n d : ℕ) := n/d
def rem (n d : ℕ) := n%d

theorem quot.program {x y : X → ℕ} (hx : Prog x) (hy : Prog y) :
    Prog (fun a => quot (x a) (y a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ => quot p.1 p.2) ?_ (Prog.pair hx hy)
  let costed := fun p : ℕ × ℕ => if p.2 == 0 then 0 else
    ((List.range p.1).filter fun i => decide ((i+1)*p.2 ≤ p.1)).length
  refine Prog.pointwise (f:=costed) (by unfold costed; find_prog) ?_
  rintro ⟨n,d⟩
  by_cases hd : d = 0
  · simp [costed,quot,hd]
  · have law (i : ℕ) : decide ((i+1)*d ≤ n) = true ↔ i < n/d := by
      rw [decide_eq_true_eq,← Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd)]
      rfl
    simp only [costed,quot,beq_iff_eq,if_neg hd,counted n _ _ law,
      Nat.min_eq_left (Nat.div_le_self n d)]

theorem rem.program {x y : X → ℕ} (hx : Prog x) (hy : Prog y) :
    Prog (fun a => rem (x a) (y a)) := by
  exact Prog.pointwise (Prog.minus hx (Prog.times hy (quot.program hx hy)))
    (fun _ => Nat.mod_eq_sub_mul_div.symm)

def clip (n : ℕ) (k : ℕ) := min (n+2) (2^k)

def clipNext (p : (ℕ × ℕ) × ℕ × ℕ) :=
  if decide (p.1.1+2 ≤ 2*p.2.2) then p.1.1+2 else 2*p.2.2

theorem clipped (p : ℕ × ℕ) (j : ℕ) :
    advance (fun _ => 1) clipNext p j = clip p.1 j := by
  induction j with
  | zero => simp [advance,clip]
  | succ j ih =>
    rw [advance,ih]
    simp only [clipNext,clip,decide_eq_true_eq,← min_def,← Nat.mul_min_mul_left,
      Nat.pow_succ',← min_assoc]
    rw [Nat.min_eq_left (show p.1+2 ≤ 2*(p.1+2) by omega)]

theorem clip.program {x y : X → ℕ} (hx : Prog x) (hy : Prog y) :
    Prog (fun a => clip (x a) (y a)) := by
  have fits : Fits (fun p : ℕ × ℕ => p.2) (fun _ => 1) clipNext := by
    refine ⟨.arg + .fix 2,?_⟩
    intro p j _
    rw [clipped,wt_num,Bound.add_eval,Bound.arg_eval,wt_pair,wt_num,wt_num]
    exact le_trans (min_le_left ..) (Nat.add_le_add_right (Nat.le_add_right _ _) _)
  have cg := Prog.loop (by find_prog) Prog.lit (by unfold clipNext; find_prog) fits
  exact Prog.seq (Prog.pointwise cg (fun p => clipped p p.2)) (Prog.pair hx hy)

/-- The bit length of a positive integer written as n+1. -/
def bits (n : ℕ) := Nat.log 2 (n+1) + 1

theorem bits_le (n : ℕ) : bits n ≤ n+1 :=
  Nat.succ_le_of_lt (Nat.log_lt_self _ (Nat.succ_ne_zero _))

theorem bits_pow (n : ℕ) : n+1 < 2^bits n ∧ 2^bits n ≤ 2*(n+1) := by
  refine ⟨Nat.lt_pow_succ_log_self (by decide : 1<2) _,?_⟩
  rw [bits,Nat.pow_succ']
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_iff_le_log (by decide : 1<2)
    (Nat.succ_ne_zero _)).mpr le_rfl)

theorem bits_code : Prog bits := by
  let costed := fun n : ℕ => ((List.range (n+1)).filter
    fun i => decide (clip n i ≤ n+1)).length
  refine Prog.pointwise (f:=costed) (by unfold costed; find_prog) ?_
  intro n
  have law (i : ℕ) : decide (clip n i ≤ n+1) = true ↔ i < bits n := by
    rw [decide_eq_true_eq,clip,min_le_iff,Nat.pow_le_iff_le_log (by decide : 1<2)
       (Nat.succ_ne_zero _),bits]
    exact or_iff_right (Nat.not_succ_le_self (n+1)) |>.trans (Nat.lt_succ_iff.symm)
  exact (counted _ _ _ law).trans (Nat.min_eq_left (bits_le n))

theorem bits.program {x : X → ℕ} (hx : Prog x) : Prog (fun a => bits (x a)) :=
  Prog.seq bits_code hx

def mask (n : ℕ) := 2^bits n - 1

theorem mask.program {x : X → ℕ} (hx : Prog x) : Prog (fun a => mask (x a)) := by
  have fit : Limited (fun n => 2^bits n) :=
    ⟨Bound.fix 2 * (Bound.arg+1),fun n => (bits_pow n).2⟩
  exact Prog.minus ((width_code bits_code fit).seq hx) Prog.lit

end Strip
end SafeFind
