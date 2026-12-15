import ExtractCounters

/-! The bound applies inside every nested body and invocation, including
all intermediate values, partial sums, head addresses and both reader stacks.
An invocation materializes the entire array and the capped tape. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

namespace Loop
open Schedule Source
variable {X Y : Type} {r : X → Env}


def Expr.bounded (b : ℕ) : Expr → Env → Prop
  | .const k,_ => k ≤ b
  | .size,v => v.n ≤ b
  | .top,v => v.index 0 ≤ b
  | .old a,v => bounded b a v.pop
  | .coin a,v => bounded b a v ∧ (Expr.coin a).eval v ≤ b
  | .op o a c,v => bounded b a v ∧ bounded b c v ∧ (Expr.op o a c).eval v ≤ b
  | .cond p a c,v =>
    bounded b p v ∧ bounded b a v ∧ bounded b c v ∧ (Expr.cond p a c).eval v ≤ b
  | .input p a c,v =>
    bounded b p v ∧ bounded b a v ∧ bounded b c v ∧ (Expr.input p a c).eval v ≤ b
  | .total n body,v =>
    bounded b n v ∧ (∀ i : Fin (n.eval v), bounded b body (v.push i.val)) ∧
    (∀ A : Finset (Fin (n.eval v)), (∑ i ∈ A, body.eval (v.push i.val)) ≤ b)
  | .invoke C w t p s f,v =>
    bounded b w v ∧ bounded b t v ∧ bounded b f v ∧
    (∀ d : Fin 15, ∀ i j k : Fin (w.eval v), bounded b p (v.cell d.val i.val j.val k.val)) ∧
    (∀ i : Fin (t.eval v), bounded b s (v.push i.val)) ∧
    (15*(w.eval v)^3 + t.eval v + C.n + 32 ≤ b) ∧
    (∀ m r, ∀ j ≤ t.eval v, C.small (C.exec m r j) b) ∧
    (Expr.invoke C w t p s f).eval v ≤ b

theorem Expr.control (a : Expr) (v : Env) (s b : ℕ) (h : v.fit s)
    (hb : a.budget s ≤ b) : a.bounded b v := by
  have h₀ := (a.fits _ _ h).trans hb
  induction a generalizing v s with
  | const | size | top => exact h₀
  | old a ha =>
    have hx : v.pop.fit s := ⟨h.1,fun i => h.2 (i+1)⟩
    exact ha _ _ hx (by rw [budget] at hb; omega) h₀
  | coin a ha =>
    have hl : a.budget s ≤ b := by rw [budget] at hb; omega
    exact ⟨ha _ _ h hl ((a.fits _ _ h).trans hl),h₀⟩
  | op o a c ha hc =>
    rw [budget] at hb
    have hs : a.budget s + c.budget s + 2 ≤ b :=
      le_trans (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)) hb
    exact ⟨ha _ _ h (by omega) ((a.fits _ _ h).trans (by omega)),
      hc _ _ h (by omega) ((c.fits _ _ h).trans (by omega)),h₀⟩
  | cond p a c hp ha hc | input p a c hp ha hc =>
    rw [budget] at hb
    exact ⟨hp _ _ h (by omega) ((p.fits _ _ h).trans (by omega)),
      ha _ _ h (by omega) ((a.fits _ _ h).trans (by omega)),
      hc _ _ h (by omega) ((c.fits _ _ h).trans (by omega)),h₀⟩
  | total n a hn ha =>
    rw [budget] at hb
    have hl := Nat.le_mul_of_pos_left (a.budget (s+n.budget s)+2)
      (by omega : 0<n.budget s+1)
    have h₂ := n.fits _ _ h
    refine ⟨hn _ _ h (by omega) (by omega),?_,?_⟩
    · intro i
      have hv := Env.push_fit h (i.isLt.le.trans h₂)
      exact ha _ _ hv (by omega) ((a.fits _ _ hv).trans (by omega))
    · intro A
      rw [eval] at h₀
      exact le_trans (sum_le_sum_of_subset (subset_univ A)) h₀
  | invoke C w t p r f hw ht hp hr hf =>
    rw [budget] at hb
    have hw' := w.fits _ _ h
    have ht' := t.fits _ _ h
    have hh : 0 < 15 * (w.budget s + 1)^3 := by positivity
    have hb₁ := Nat.le_mul_of_pos_left (p.budget (s+w.budget s+15)+2) hh
    have hb₂ := Nat.le_mul_of_pos_left (r.budget (s+t.budget s)+C.n+32)
      (by omega : 0<t.budget s+1)
    have ha₁ := Nat.le_mul_of_pos_right (15*(w.budget s+1)^3)
      (by omega : 0<p.budget (s+w.budget s+15)+2)
    have hpw : w.eval v ^ 3 ≤ (w.budget s + 1)^3 := Nat.pow_le_pow_left (by omega) 3
    refine ⟨hw _ _ h (by omega) (by omega),ht _ _ h (by omega) (by omega),
      hf _ _ h (by omega) ((f.fits _ _ h).trans (by omega)),?_,?_,by omega,?_,h₀⟩
    · intro d i j k
      have hv := Env.cell_fit h d.isLt (i.isLt.trans_le hw') (j.isLt.trans_le hw')
        (k.isLt.trans_le hw')
      exact hp _ _ hv (by omega) ((p.fits _ _ hv).trans (by omega))
    · intro i
      have hv := Env.push_fit h (i.isLt.le.trans ht')
      exact hr _ _ hv (by omega) ((r.fits _ _ hv).trans (by omega))
    · intro M stream j hj
      have H : j ≤ b := by omega
      obtain ⟨l,r₀,i,k₀,k⟩ := C.storage M stream j
      exact ⟨l.trans H,r₀.trans H,i.trans H,k₀.trans H,k.trans H⟩

#print axioms Expr.control

namespace SearchCode

def stores (S : SearchCode) (b : ℕ) {n : ℕ} (M : CNF n) (s : Stream) : Prop :=
  2*n*n+n+1 ≤ b ∧ S.coins n ≤ b ∧ S.length.bounded b (blank n) ∧
    S.live.bounded b (Env.init M s) ∧
    ∀ i : Fin n, S.digit.bounded b ((Env.init M s).push i.val)

/-- A single bound pays for the input, tape, all counters and arrays.
When there are zero coordinates to write, there is no digit call. -/
theorem registers (S : SearchCode) {n b : ℕ} (M : CNF n) (s : Stream)
    (h : S.bound n ≤ b) : S.stores b M s := by
  have hw := (S.coins_le n).trans h
  unfold bound at h
  have hm : (Env.init M s).fit n := ⟨le_rfl,fun _ => Nat.zero_le _⟩
  refine ⟨by omega,hw,
    S.length.control _ n b ⟨le_rfl,fun _ => Nat.zero_le _⟩ (by omega),
    S.live.control _ n b hm (by omega),?_⟩
  intro i
  have hh := Nat.le_mul_of_pos_left (S.digit.budget n + 1) (Nat.zero_lt_of_lt i.isLt)
  exact S.digit.control _ n b
    ⟨le_rfl,fun j => by simp only [Env.push,Env.init]; split <;> omega⟩ (by omega)

end SearchCode
#print axioms SearchCode.registers

end Loop
end
end PublicExtraction
