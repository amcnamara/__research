import PhysicalPnp.FixedSearchDotSpacer
import PhysicalPnp.FixedSearchDotCrossingWork

/-! Each raw spacer cut carries the same inner-product question. Count
head motion across all those cuts before the first reply, then charge each
wrong reply to a genuinely missing witness on the original positive file. -/
namespace PhysicalPnp.FixedSearch.DotSpacer

open QuantumRawParity (Bits)

def population (n g : ℕ) (p : Bits n × Bits n) := file g p.1 p.2

def failed (n g : ℕ) (ask : Bits n → Bits n → Word → Bool) : Finset (Bits n × Bits n) :=
  Finset.univ.filter (fun p => (trial (ask p.1 p.2) (population n g p)).isNone)

theorem time_error (M : Machine) (g k : ℕ) (time : Bits n → Bits n → ℕ)
    (ask : Bits n → Bits n → Word → Bool)
    (halts : ∀a b,(M.run (M.initial (query g a b) []) (time a b)).control = .halt (ask a b (query g a b)))
    (room : 8*(Crossing.alphabet M)^k ≤ 2^n) :
    8*g*(k+1)*2^(2*n) ≤ 4*(8*g)*(k+1)*(failed n g ask).card +
      2*∑p : Bits n × Bits n,time p.1 p.2 := by
  let out (a b : Bits n) := ask a b (query g a b)
  have sep (j : ℤ) (mem : j ∈ cuts n g) : DotCrossing.Separated M j (query (n:=n) g) :=
    DotCrossing.separated_of_layout M j _ (positive mem)
      (fun a b b' => before a b b' j mem) (fun a a' b => after a a' b j mem)
  have total := DotCrossing.sum_cuts M (cuts n g) (query g) sep time out halts k room
  rw [count] at total
  have sub : DotCrossing.errors out ⊆ failed n g ask := by
    rintro ⟨a,b⟩ bad
    have wrong := (Finset.mem_filter.mp bad).2
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    change (trial (ask a b) (file g a b)).isNone = true
    cases h : trial (ask a b) (file g a b) with
    | none => rfl
    | some w => exact False.elim (wrong (first_reply g a b _ (by simp [h])))
  exact total.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Finset.card_le_card sub)) _)

/-- The real clocked guest needs no promise about where it looks, how
often it crosses, when it would have halted, or what its output encodes. -/
theorem eighth (n g i u k : ℕ) (positive : 0<g)
    (room : 8*((u+1)*(i+5)+4)^k ≤ 2^n) (early : u+1 ≤ 2*g*(k+1)) :
    2^(2*n) ≤ 8*(failed n g (fun _ _ => Program.answer (catalog i) u)).card := by
  let A := g*(k+1)
  let E := (failed n g (fun _ _ => Program.answer (catalog i) u)).card
  let P := 2^(2*n)
  have native := time_error (n:=n) (TimedGuest.machine i u) g k (fun _ _ => u+1)
    (fun _ _ => Program.answer (catalog i) u) (fun a b => TimedGuest.native i u (query g a b))
    (by rwa [DotCrossing.guest_alphabet])
  have pop : Fintype.card (Bits n × Bits n) = P := by
    simp [P,Bits,Fintype.card_fun,two_mul,pow_add]
  simp only [Finset.sum_const,Finset.card_univ,pop,smul_eq_mul] at native
  have timeCap : 2*(P*(u+1)) ≤ 4*A*P := calc
    _ ≤ 2*(P*(2*g*(k+1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ early)
    _ = _ := by dsimp [A]; ring
  have scaled : 4*A*P ≤ 4*A*(8*E) := by
    dsimp only [A,E,P] at *
    nlinarith only [native,timeCap]
  change P ≤ 8*E
  exact Nat.le_of_mul_le_mul_left scaled (by dsimp [A]; positivity)

end PhysicalPnp.FixedSearch.DotSpacer
