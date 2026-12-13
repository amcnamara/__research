/-! Selecting the first affordable systematic set of a restricted affine
word. Counts are those of one hypothetical witness. The unprocessed
coordinates can still carry residual weight. -/

namespace PublicPairSystematicSets

theorem cheap (a : List Nat) (c tail e : Nat)
    (total : a.sum + tail ≤ e) (slots : e < a.length * (c+1)) :
    ∃ p s : List Nat, ∃ x : Nat, a = p ++ x :: s ∧
      x ≤ c ∧ x + s.sum + tail ≤ e := by
  induction a generalizing e with
  | nil => simp at slots
  | cons x xs ih =>
    rw [List.sum_cons] at total
    by_cases h : x ≤ c
    · exact ⟨[], xs, x, rfl, h, total⟩
    rw [List.length_cons, Nat.succ_mul] at slots
    obtain ⟨p, s, y, eq, low, cost⟩ := ih (e-x) (by omega) (by omega)
    exact ⟨x :: p, s, y, by simp [eq], low, by omega⟩

/-- A candidate agreeing on a systematic set has the same remaining
    outside weight. Charge arbitrary positions before that set. -/
theorem transfer (a : List Nat) (c tail e m b h N : Nat)
    (cost : List Nat → Nat)
    (total : a.sum + tail ≤ e) (slots : e < (m+1) * (c+1))
    (len : a.length = m+1)
    (recover : ∀ (p s : List Nat) (x : Nat), a = p ++ x :: s → x ≤ c →
        cost p ≤ h + (b+1)*p.length + (x+s.sum+tail))
    (cut : 128*(h+e) ≤ 33*N) (discard : 16*(b+1)*m ≤ N) :
    ∃ p : List Nat, p.length ≤ m ∧ 128*cost p ≤ 41*N := by
  obtain ⟨p,s,x,eq,low,small⟩ := cheap a c tail e total (by rwa [len])
  have price := recover p s x eq low
  rw [eq, List.length_append, List.length_cons] at len
  have hp : p.length ≤ m := by omega
  have bound := Nat.mul_le_mul_left (b+1) hp
  rw [Nat.mul_assoc] at discard
  exact ⟨p, hp, by omega⟩

/-- Translate the rank window to the discarded budget.
    Here e = 2t + margin - h. -/
theorem window (N b c h e margin : Nat)
    (extra : 128*(b+1)*margin ≤ N)
    (budget : 4*(h+e) = N+4*margin)
    (rank : (b+1)*N ≤ 4*(b+1)*h + c*N/4) :
    128*(h+e) ≤ 33*N ∧ 16*(b+1)*(e/(c+1)) ≤ N := by
  have lift := Nat.mul_le_mul_left (b+1) (show 4*(h+e) ≤ N+4*margin by omega)
  have gm := Nat.mul_le_mul_right margin (show 128 ≤ 128*(b+1) by omega)
  simp only [Nat.mul_add, ← Nat.mul_assoc] at lift
  rw [Nat.mul_comm (b+1) 4, Nat.mul_assoc 4, Nat.mul_assoc 4] at lift
  rw [Nat.mul_assoc 4] at rank
  have margin0 : 128*margin ≤ N := Nat.le_trans gm extra
  rw [Nat.mul_assoc 4 (b+1) margin] at lift
  rw [Nat.mul_assoc 128] at extra
  have big : 16*((b+1)*e) ≤ (c+1)*N := by
    rw [Nat.succ_mul c N]
    omega
  refine ⟨by omega, ?_⟩
  have division := Nat.mul_div_le e (c+1)
  have paid := Nat.mul_le_mul_left (16*(b+1)) division
  rw [← Nat.mul_assoc, Nat.mul_comm _ (c+1), Nat.mul_assoc, Nat.mul_assoc 16 (b+1) e] at paid
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans paid big) (by omega)

#print axioms cheap
#print axioms transfer
#print axioms window
end PublicPairSystematicSets
