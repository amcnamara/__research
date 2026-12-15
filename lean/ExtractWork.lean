import ExtractSyntax

/-! The work count includes all subcalls at their true loop indices,
a dense serialization of all fifteen ports and every possible reader step.
Costs are in elementary natural operations on polynomially bounded data. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false


namespace Loop

def Poly (f : ℕ → ℕ) := ∃ d : ℕ, ∀ n, f n ≤ (n+2)^d

namespace Poly

variable {f g : ℕ → ℕ}

theorem const (k : ℕ) : Poly (fun _ => k) :=
  ⟨k,fun n => (Nat.lt_pow_self (by omega : 1 < n+2)).le⟩

theorem size : Poly (fun n => n) := ⟨1, fun n => by simp⟩

theorem add (hf : Poly f) (hg : Poly g) : Poly fun n => f n + g n := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  exact ⟨i+j+1,fun n => Schedule.Fits.add (hi n) (hj n) (by omega)⟩

theorem mul (hf : Poly f) (hg : Poly g) : Poly fun n => f n * g n := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  exact ⟨i+j,fun n => Schedule.Fits.mul (hi n) (hj n)⟩

theorem pow (hf : Poly f) (k : ℕ) : Poly fun n => f n ^ k := by
  obtain ⟨i,hi⟩ := hf
  exact ⟨i*k,fun n => Schedule.Fits.raise (hi n) k⟩

theorem comp (hf : Poly f) (hg : Poly g) : Poly fun n => f (g n) := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg.add (const 2)
  exact ⟨j*i,fun n => (hi _).trans (Schedule.Fits.raise (hj n) i)⟩

theorem smaller (hg : Poly g) (h : ∀ n, f n ≤ g n) : Poly f := by
  obtain ⟨i,hi⟩ := hg
  exact ⟨i,fun n => (h n).trans (hi n)⟩

end Poly

theorem Expr.polynomial (a : Expr) : Poly a.budget := by
  induction a with
  | const k => exact ((Poly.const k).add Poly.size).add (Poly.const 2)
  | size | top => exact Poly.size.add (Poly.const 2)
  | old a ha | coin a ha => exact ha.add (Poly.const 2)
  | op o a b ha hb => exact ((ha.add hb).add (Poly.const 2)).pow 2
  | cond c a b hc ha hb | input c a b hc ha hb =>
    exact ((hc.add ha).add hb).add (Poly.const 3)
  | total n body hn hi =>
    exact hn.add ((hn.add (Poly.const 1)).mul
      ((hi.comp (Poly.size.add hn)).add (Poly.const 2)))
  | invoke C width ticks bus tape fallback ha hb hc hd he =>
    have hA := (Poly.size.add ha).add (Poly.const 15)
    have hB := Poly.size.add hb
    have c := ((Poly.const 15).mul ((ha.add (Poly.const 1)).pow 3)).mul
      ((hc.comp hA).add (Poly.const 2))
    have d := (hb.add (Poly.const 1)).mul
      (((hd.comp hB).add (Poly.const C.n)).add (Poly.const 32))
    exact (((ha.add hb).add he).add c).add d

def Expr.work : Expr → Env → ℕ
  | .const _,_ | .size,_ | .top,_ => 1
  | .old a,e => work a e.pop + 1
  | .coin a,e => work a e + 1
  | .op _ a b,e => work a e + work b e + 1
  | .cond c a b,e | .input c a b,e => work c e + work a e + work b e + 1
  | .total n body,e =>
    work n e + 1 + ∑ i : Fin (n.eval e), (work body (e.push i.val)+1)
  | .invoke C width ticks bus tape fallback,e =>
    let a := width.eval e
    let b := ticks.eval e
    let fill := ∑ d : Fin 15, ∑ i : Fin a, ∑ j : Fin a, ∑ k : Fin a,
      (work bus (e.cell d.val i.val j.val k.val) + 1)
    let clock := ∑ i : Fin b, (work tape (e.push i.val) + C.n + 32)
    work width e + work ticks e + work fallback e + fill + clock + 1

theorem loop_le {a b m : ℕ} {f : Fin a → ℕ} (h : a ≤ b)
    (hu : ∀ i, f i ≤ m) : (∑ i, f i) ≤ b*m := by
  have he := sum_le_card_nsmul univ f m fun i _ => hu i
  rw [card_univ,Fintype.card_fin,smul_eq_mul] at he
  exact he.trans (Nat.mul_le_mul_right m h)

theorem Expr.cost (a : Expr) (e : Env) (s : ℕ) (h : e.fit s) :
    a.work e ≤ a.budget s := by
  induction a generalizing e s with
  | const | size | top => simp only [work,budget]; omega
  | old a ih =>
    have hh := ih e.pop s ⟨h.1,fun i => h.2 (i+1)⟩
    rw [work,budget]; omega
  | coin a ih =>
    have := ih _ _ h
    rw [work,budget]; omega
  | op o a b ia ib =>
    have := ia _ _ h
    have := ib _ _ h
    rw [work,budget]
    exact le_trans (by omega : _ ≤ a.budget s + b.budget s + 2)
      (by have : 0 < a.budget s + b.budget s + 2 := by omega
          rw [pow_two]; exact Nat.le_mul_of_pos_right _ this)
  | cond c a b hc ha hb | input c a b hc ha hb =>
    have := hc _ _ h
    have := ha _ _ h
    have := hb _ _ h
    rw [work,budget]; omega
  | total n body hn hi =>
    have h₁ := hn _ _ h
    have h₂ := n.fits e s h
    have hb := loop_le (f := fun i : Fin (n.eval e) => body.work (e.push i.val)+1) h₂
      (m := body.budget (s+n.budget s)+1)
      (fun i => Nat.add_le_add_right (hi _ _ (Env.push_fit h (i.isLt.le.trans h₂))) _)
    rw [work,budget]
    rw [Nat.add_mul,Nat.mul_add,one_mul]
    dsimp only at hb
    rw [Nat.mul_add] at hb
    omega
  | invoke C width ticks bus tape fallback ha hb hc hd he =>
    have aw := ha _ _ h
    have bw := hb _ _ h
    have ew := he _ _ h
    have av := width.fits _ _ h
    have bv := ticks.fits _ _ h
    let q := bus.budget (s+width.budget s+15)+2
    let r := tape.budget (s+ticks.budget s)+C.n+32
    have d : (∑ i : Fin (ticks.eval e), (tape.work (e.push i.val)+C.n+32)) ≤
        ticks.budget s * r := by
      exact loop_le bv fun i => Nat.add_le_add_right (Nat.add_le_add_right
        (hd _ _ (Env.push_fit h (i.isLt.le.trans bv))) _) _
    have z := av.trans (Nat.le_succ _)
    have c : (∑ d : Fin 15, ∑ i : Fin (width.eval e), ∑ j : Fin (width.eval e),
        ∑ k : Fin (width.eval e), (bus.work (e.cell d.val i.val j.val k.val)+1)) ≤
        15 * (width.budget s+1)^3 * q := by
      have hx : ∀ m, 15*m^3*q = 15*(m*(m*(m*q))) := by intro m; ring
      rw [hx]
      apply loop_le le_rfl
      intro port
      apply loop_le z
      intro i
      apply loop_le z
      intro j
      apply loop_le z
      intro k
      have hh := hc _ _ (Env.cell_fit h port.isLt (i.isLt.trans_le av)
        (j.isLt.trans_le av) (k.isLt.trans_le av))
      unfold q; omega
    rw [work,budget]
    change _ ≤ _ + (ticks.budget s+1)*r
    rw [Nat.add_mul,one_mul]
    have hr : 0 < r := by unfold r; omega
    unfold q at c
    omega

#print axioms Expr.cost
#print axioms Expr.polynomial
end Loop
end
end PublicExtraction
