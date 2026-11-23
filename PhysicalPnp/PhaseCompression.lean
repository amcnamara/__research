import PhysicalPnp.CubicEncoding
import PhysicalPnp.QuadraticPhaseCost

/-! Divisibility constrains representations of an interference sum by quadratic
pieces, even after a coordinate change, a change in dimension, or an integer weight per piece. -/

namespace PhysicalPnp.PhaseCompression

open Std.Sat

/-- A piece can have its own dimension and carry any integer multiplicity. -/
structure Piece where
  bits : ℕ
  phase : QuadraticPhase.Quad bits
  weight : ℤ

noncomputable def Piece.mass (p : Piece) : ℤ := p.weight * QuadraticPhase.gap p.phase

/-- Each piece loses at most k dimensions from the ambient register.
The integer sum is the only compatibility condition imposed on the pieces. -/
def Decomposes (ambient k : ℕ) (gap : ℤ) : Prop :=
  ∃ pieces : List Piece, (∀ p ∈ pieces, ambient ≤ p.bits + k) ∧ (pieces.map Piece.mass).sum = gap

private theorem mass_dvd (pieces : List Piece) (e : ℕ)
    (large : ∀ p ∈ pieces, e ≤ (p.bits+1)/2) : (2:ℤ)^e ∣ (pieces.map Piece.mass).sum := by
  induction pieces with
  | nil => simp
  | cons p tail ih =>
    apply dvd_add
    · apply dvd_mul_of_dvd_right _ p.weight
      exact (pow_dvd_pow (2:ℤ) (large p (by simp))).trans (QuadraticPhase.quadratic_divisibility p.phase)
    · exact ih fun q h => large q (by simp [h])

/-- Extra degrees of freedom and rescaling can be budgeted independently. -/
theorem dimension_bound {n extra scale k v : ℕ} {g oddPart : ℤ}
    (factor : g = 2^v*(2*oddPart+1))
    (rep : Decomposes (n+extra) k (2^scale*g)) : n+extra ≤ 2*(v+scale)+k := by
  by_contra! bad
  obtain ⟨pieces, dims, total⟩ := rep
  have div := mass_dvd pieces (v+scale+1) fun q h => by
    have := dims q h
    omega
  rw [total, factor, pow_succ, ← mul_assoc, ← pow_add, Nat.add_comm scale v] at div
  have oddEven := (mul_dvd_mul_iff_left (pow_ne_zero (v+scale) (by decide : (2:ℤ) ≠ 0))).mp div
  omega

/-- The exponent attached to each local constraint cancels against its two new wires. -/
theorem compiler_scale {n extra scale k h : ℕ} (f : CNF (Fin n)) (j : ℤ)
    (count : (Fintype.card (ParsimoniousCNF.Models f) : ℤ) = 2^h*(2*j+1))
    (rep : Decomposes (CubicEncoding.variableCount f+extra) k
      (2^scale * CubicEncoding.gap (CubicEncoding.compile f))) :
    n+extra ≤ k+2*scale+2*h+1 := by
  have factor : CubicEncoding.gap (CubicEncoding.compile f) =
      2^(LocalCNF.records f+1+h)*(2*j+1) := by
    rw [CubicEncoding.compile_gap, count, pow_add (2:ℤ) (LocalCNF.records f+1) h, mul_assoc]
  have bound := dimension_bound factor rep
  rw [(CubicEncoding.compile_bounds f).1] at bound
  omega

/-- Adding a new ambient bit while preserving the mean sign doubles the unnormalized gap. -/
theorem compiler_mean {n extra k h : ℕ} (f : CNF (Fin n)) (j : ℤ)
    (count : (Fintype.card (ParsimoniousCNF.Models f) : ℤ) = 2^h*(2*j+1))
    (rep : Decomposes (CubicEncoding.variableCount f+extra) k
      (2^extra * CubicEncoding.gap (CubicEncoding.compile f))) : n ≤ k+extra+2*h+1 := by
  have := compiler_scale f j count rep
  omega

theorem verifier_mean (V : Machine) (x : Word) {w t extra k h : ℕ}
    (total : Thermal.TotalAt V x w t) (j : ℤ)
    (count : (Fintype.card (Thermal.AcceptingCertificates V x w t) : ℤ) = 2^h*(2*j+1))
    (rep : let f := ParsimoniousCNF.verifierCNF V x w t
      Decomposes (CubicEncoding.variableCount f+extra) k (2^extra * CubicEncoding.gap (CubicEncoding.compile f))) :
    HistoryCNF.variableCount (HistoryCNF.siteCount V) w (t+t+1) ≤ k+extra+2*h+1 := by
  apply compiler_mean (ParsimoniousCNF.verifierCNF V x w t) j _ rep
  rwa [ParsimoniousCNF.model_count V x w t total]

/-- An always-yes, one-step decision with no certificate bits already exhibits
the odd-count obstruction as its encoding deadline grows. -/
theorem always_yes_bound (x : Word) {t extra k : ℕ} (ht : 1 ≤ t)
    (rep : let f := ParsimoniousCNF.verifierCNF ParsimoniousCNF.alwaysYes x 0 t
      Decomposes (CubicEncoding.variableCount f+extra) k (2^extra * CubicEncoding.gap (CubicEncoding.compile f))) :
    HistoryCNF.variableCount (HistoryCNF.siteCount ParsimoniousCNF.alwaysYes) 0 (t+t+1) ≤ k+extra+1 := by
  let V := ParsimoniousCNF.alwaysYes
  have yes (w : Word) : (V.run (V.initial x w) t).control = .halt true := V.halt_persists _ ht rfl
  let equiv : Thermal.AcceptingCertificates V x 0 t ≃ Thermal.Certificate 0 :=
    ⟨Subtype.val, fun c => ⟨c,yes _⟩, fun _ => rfl, fun _ => rfl⟩
  have count := Thermal.certificate_count 0
  have unique : Fintype.card (Thermal.AcceptingCertificates V x 0 t) = 1 := by
    rw [Fintype.card_congr equiv]
    omega
  have bound := verifier_mean (h := 0) V x (fun w _ => ⟨true,yes w⟩) 0 (by simp [unique]) rep
  simpa using bound

theorem one_step_budget (x : Word) {extra k : ℕ}
    (rep : let f := ParsimoniousCNF.verifierCNF ParsimoniousCNF.alwaysYes x 0 1
      Decomposes (CubicEncoding.variableCount f+extra) k (2^extra * CubicEncoding.gap (CubicEncoding.compile f))) :
    895 ≤ k+extra := by
  have bound : 896 ≤ k+extra+1 := always_yes_bound x (t := 1) (by decide) rep
  omega

end PhysicalPnp.PhaseCompression
