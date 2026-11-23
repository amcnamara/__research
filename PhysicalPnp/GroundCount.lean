import PhysicalPnp.ThermalDecision

/-! Counting clean histories exactly and comparing two initializations. -/

namespace PhysicalPnp.Thermal

open Verification

def honest (V : Machine) (x : Word) {s : ℕ} (c : Certificate s) (t : ℕ) : History V.Site t :=
  build V.signalRule (initialWindow (loadPair V.device x (word c)) 0 t)

abbrev Ground (V : Machine) (x : Word) (s t : ℕ) :=
  {a : Configuration V s t // cost V x a = 0}

abbrev AcceptingCertificates (V : Machine) (x : Word) (s p : ℕ) :=
  {c : Certificate s // (V.run (V.initial x (word c)) p).control = .halt true}

private theorem unique_history {V : Machine} {x : Word} {s t : ℕ}
    {c : Certificate s} {h : History V.Site t} (zero : cost V x (c,h) = 0) :
    h = honest V x c t := (check_iff_build ..).mp ((energy_zero_iff ..).mp zero).1

theorem honest_zero_iff (V : Machine) (x : Word) (s p : ℕ) (total : TotalAt V x s p)
    (c : Certificate s) :
    cost V x (c, honest V x c (p+p+1)) = 0 ↔
      (V.run (V.initial x (word c)) p).control = .halt true := by
  constructor
  · intro zero
    obtain ⟨b, halts⟩ := total (word c) (word_bound c)
    have obs : Observed V x (word c) (p+p+1) true := ⟨_, (energy_zero_iff ..).mp zero⟩
    exact ((observed_halt_iff V x _ _ b true halts).mp obs) ▸ halts
  · intro halts
    obtain ⟨h, checks, out⟩ := (observed_halt_iff V x _ _ true true halts).mpr rfl
    have same : h = honest V x c (p+p+1) := (check_iff_build ..).mp checks
    exact same ▸ ((energy_zero_iff ..).mpr ⟨checks, out⟩)

/-- Projecting to the certificate and constructing its honest history are mutual inverses. -/
def groundEquiv (V : Machine) (x : Word) (s p : ℕ) (total : TotalAt V x s p) :
    Ground V x s (p+p+1) ≃ AcceptingCertificates V x s p where
  toFun a := ⟨a.val.1, (honest_zero_iff V x s p total _).mp (unique_history a.property ▸ a.property)⟩
  invFun c := ⟨(c.val, honest V x c.val (p+p+1)), (honest_zero_iff V x s p total _).mpr c.property⟩
  left_inv a := Subtype.ext (Prod.ext rfl (unique_history a.property).symm)
  right_inv _ := rfl

theorem ground_count (V : Machine) (x : Word) (s p : ℕ) (total : TotalAt V x s p) :
    Fintype.card (Ground V x s (p+p+1)) = Fintype.card (AcceptingCertificates V x s p) :=
  Fintype.card_congr (groundEquiv V x s p total)

/-- Constructing the history after choosing the certificate increases its zero-energy
hit probability by the full number of possible histories per certificate. -/
theorem honest_initialization_gain (V : Machine) (x : Word) (s p : ℕ) (total : TotalAt V x s p) :
    let t := p+p+1
    (Fintype.card (Ground V x s t) : ℚ) / Fintype.card (Configuration V s t) *
      (Fintype.card V.Site : ℚ) ^ ((t+1)^2) =
      (Fintype.card (AcceptingCertificates V x s p) : ℚ) / Fintype.card (Certificate s) := by
  dsimp only
  rw [ground_count V x s p total, show Fintype.card (Configuration V s (p+p+1)) =
    _ from Fintype.card_prod .., history_card, Nat.cast_mul, Nat.cast_pow]
  haveI : Nonempty V.Site := ⟨V.device.load false .blank⟩
  have nonzero : (Fintype.card V.Site : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [← div_div, div_mul_cancel₀ _ (pow_ne_zero _ nonzero)]

end PhysicalPnp.Thermal
