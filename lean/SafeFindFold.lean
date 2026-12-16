import SafeFindFlow

/-! Check the actual two end-around carries, including the second
encoding of zero. Later columns will read the same integer sums. -/
namespace SafeFind.Strip

def fold (m z : ℕ) := rem z (m+1) + quot z (m+1)
def folded (m z : ℕ) := fold m (fold m z)
def accept (m z : ℕ) := decide (folded m z ≤ 8) || folded m z == m

variable {a m z : ℕ}

theorem fold_split (m z : ℕ) : z = m * (z/(m+1)) + fold m z := by
  have h := Nat.div_add_mod z (m+1)
  rw [Nat.succ_mul] at h
  unfold fold quot rem
  omega

theorem fold_rem (m z : ℕ) : fold m z % m = z%m := by
  exact (Nat.mul_add_mod m (z/(m+1)) (fold m z)).symm.trans
    (congrArg (· % m) (fold_split m z).symm)

theorem once_le (hz : z ≤ 10*m) : fold m z ≤ m+9 := by
  have d : z/(m+1) < 10 :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).mpr (by omega)
  have r : z % (m+1) < m+1 := Nat.mod_lt z (Nat.succ_pos m)
  unfold fold rem quot
  omega

theorem twice_le (hm : 9 < m) (hz : z ≤ 10*m) : folded m z ≤ m := by
  have h := once_le hz
  by_cases lo : fold m z < m+1
  · unfold folded
    have j := fold_split m (fold m z)
    rw [Nat.div_eq_of_lt lo,Nat.mul_zero] at j
    omega
  · have d : fold m z / (m+1) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have j := fold_split m (fold m z)
    rw [d,Nat.mul_one] at j
    unfold folded
    omega

theorem exact_fold (hm : 9 < m) (hz : z ≤ 10*m) :
    accept m z = true ↔ z % m ≤ 8 := by
  have ht := twice_le hm hz
  have eq : folded m z % m = z%m := by rw [folded,fold_rem,fold_rem]
  simp only [accept,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,←eq]
  rcases ht.eq_or_lt with e|l
  · simp [e]
  · simp [Nat.mod_eq_of_lt l,l.ne]

theorem multiple_ok (hm : 9 < m) (hz : z ≤ 10*m) (d : m ∣ z) :
    accept m z = true :=
  (exact_fold hm hz).mpr (by rw [Nat.mod_eq_zero_of_dvd d]; omega)

theorem big (h : 0<a) : 9 < modulus a := by
  have b := (radix_ok a).1
  have j := Nat.mul_pos h h
  unfold sites area at b
  omega

theorem sent_ok {r : ℕ} {p : Point} (hp : Inside a p) (hr : r<a)
    (off : ¬ (p.1=0 ∧ p.2=r)) :
    accept (modulus a) (modulus a - 1 + sumOut p (flow a r)) = true := by
  have h := sent hp hr
  rw [if_neg off] at h
  have m := big (Nat.zero_lt_of_lt hr)
  exact multiple_ok m (by omega) ⟨4,by omega⟩

theorem received_ok {r : ℕ} {p : Point} (hp : Inside a p) :
    accept (modulus a) (modulus a - 1 + sumIn a p (flow a r)) = true := by
  have h := received hp r
  have m := big (Nat.zero_lt_of_lt hp.1)
  exact multiple_ok m (by omega) ⟨7,by omega⟩

theorem fold.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => fold (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ => fold p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold fold
  find_prog

theorem folded.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => folded (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ => folded p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold folded
  find_prog

theorem accept.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => accept (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ => accept p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold accept
  find_prog

end SafeFind.Strip
