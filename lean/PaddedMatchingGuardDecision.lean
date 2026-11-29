import Std.Tactic

/-! Cost margins and the isolation readout used by the one-guard full-input transfer. -/
namespace PaddedMatchingGuardDecision

theorem size_budget (M pad links total : Nat)
    (hpad : 8*pad ≤ M) (hlinks : 64*links ≤ M)
    (hcount : total = M + pad + links) : 64*total ≤ 73*M := by omega

theorem original_and_printed_gap (M total loss : Nat) (hm : 0 < M)
    (budget : 64*total ≤ 73*M) (oldGap : 15*M ≤ 128*loss) :
    15*total ≤ 146*loss ∧ 3*total < 32*loss := by omega

/-- The old loss threshold reserves 21 M bits; the entropy costs at most
(27/2) times the padded clause count. Five bits per replicated old clause remain. -/
theorem tail_exponent (M total : Nat) (budget : 64*total ≤ 73*M) :
    27*total + 10*M ≤ 42*M := by omega

/-- The same affine hash determines every prefix bucket. -/
theorem deeper_occupied_unique {α : Type} (bucket : Nat → α → Prop)
    (nested : ∀ j l x, j ≤ l → bucket l x → bucket j x)
    (j l : Nat) (winner y : α) (iso : ∀ x, bucket j x ↔ x = winner)
    (deeper : j ≤ l) (occupied : bucket l y) : y = winner :=
  (iso y).mp (nested j l y deeper occupied)

theorem unique_one_bit {α : Type} (bucket : α → Prop) (winner : α)
    (iso : ∀ x, bucket x ↔ x = winner) (bit : α → Bool) :
    (∃ x, bucket x ∧ bit x = true) ↔ bit winner = true := by
  constructor
  · rintro ⟨x,hx,hb⟩
    simpa [(iso x).mp hx] using hb
  · intro hw
    exact ⟨winner,(iso winner).mpr rfl,hw⟩

/-- A dyadic scale within [3K/2,3K] gives uniform isolation price at least 2/9. -/
theorem isolation_price (k m : Int) (lo : m ≤ 3*k) (hi : 3*k ≤ 2*m) :
    2*(m*m) ≤ 9*(k*(m-k)) := by
  have h : 0 ≤ (3*k-m)*(2*m-3*k) :=
    Int.mul_nonneg (by omega) (by omega)
  have h1 : (3*k)*(2*m) = (3*2)*(k*m) := by ac_rfl
  have h2 : (3*k)*(3*k) = (3*3)*(k*k) := by ac_rfl
  have h3 : m*(2*m) = 2*(m*m) := by ac_rfl
  have h4 : m*(3*k) = 3*(k*m) := by ac_rfl
  simp only [Int.sub_mul,Int.mul_sub,h1,h2,h3,h4] at h
  rw [Int.mul_sub]
  omega

#print axioms size_budget
#print axioms original_and_printed_gap
#print axioms tail_exponent
#print axioms deeper_occupied_unique
#print axioms unique_one_bit
#print axioms isolation_price

end PaddedMatchingGuardDecision
