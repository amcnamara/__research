import PhysicalPnp.ParityGuardFormula
import PhysicalPnp.ParityGuardLayout
import PhysicalPnp.ClauseParityTernary

/-! The fixed positive-weight layout preserves every accepting bounded
certificate of an ordinary verifier, with one physical configuration per
certificate. Resource bounds use the existing verifier compilation budget. -/
namespace PhysicalPnp.ParityGuardVerifier

open ParityGuardFormula (Index geometry magnitude value)
open LocalReferenceSpin (Formula Spin cap)

theorem genuine_geometry (n : ℕ) : Function.Injective (geometry n) ∧ ∀e,(geometry n e).Nonempty :=
  ⟨ParityGuard.support_injective _ (ParityGuardFormula.keys_unique n) (fun i=>(ParityGuardFormula.key_spec i).2),
   ParityGuard.support_nonempty _ (fun i=>(ParityGuardFormula.key_spec i).2)⟩

def formula (V : Machine) (x : Word) (w t : ℕ) :=
  ClauseParityTernary.compile (ParsimoniousCNF.verifierCNF V x w t)

/-- Both directions of the correspondence retain an explicit witness. -/
def certificates (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) :
    {v // value (formula V x w t) v=0} ≃ Thermal.AcceptingCertificates V x w t :=
  (ParityGuardFormula.models _ (ClauseParityTernary.width_three _)).trans
    ((ClauseParityTernary.models _).trans (ParsimoniousCNF.verifierModelsEquiv V x w t total))

theorem certificate_count (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) :
    Fintype.card {v // value (formula V x w t) v=0}=Fintype.card (Thermal.AcceptingCertificates V x w t) :=
  Fintype.card_congr (certificates V x w t total)

theorem accepts (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) :
    (∃v,value (formula V x w t) v=0) ↔
      ∃z : Word,z.length≤w ∧ (V.run (V.initial x z) t).control=.halt true := by
  rw [←ParsimoniousCNF.verifierCNF_sat_iff V x w t total]
  let bij := (ParityGuardFormula.models _ (ClauseParityTernary.width_three (ParsimoniousCNF.verifierCNF V x w t))).trans
    (ClauseParityTernary.models _)
  exact nonempty_subtype.symm.trans (bij.nonempty_congr.trans nonempty_subtype)

theorem polynomial_budget (V : Machine) (w t : Polynomial ℕ) (x : Word) :
    let F := ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)
    let G := ClauseParityTernary.compile F
    let P := (PlanarVerifierReadout.resourcePolynomial V w t).eval x.length
    Fintype.card (ParityGuard.Cell (Index (Fintype.card (Spin F))))≤2*P^3+1 ∧
      (∑e,magnitude G e)≤1+4*P^3*(64*P+1) := by
  let F := ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)
  let P := (PlanarVerifierReadout.resourcePolynomial V w t).eval x.length
  have area := (PlanarVerifierReadout.verifier_resources V w t x).1
  rw [PlanarSpinGrid.grid_area] at area
  change (Fintype.card (Spin F)+1)*(cap F+1)≤P at area
  have sites := (Nat.le_mul_of_pos_right (Fintype.card (Spin F)+1) (Nat.zero_lt_succ (cap F))).trans area
  have clauses := (Nat.le_mul_of_pos_left (cap F+1) (Nat.zero_lt_succ (Fintype.card (Spin F)))).trans area
  have cube := Nat.pow_le_pow_left sites 3
  have output := (ClauseParityTernary.clause_count F).trans (Nat.mul_le_mul_left 8 clauses)
  refine ⟨(ParityGuardFormula.geometry_budget _).1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 cube) 1),?_⟩
  apply (ParityGuardFormula.magnitude_budget _ (ClauseParityTernary.width_three F)).2.trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul (Nat.mul_le_mul_left 4 cube)
  exact Nat.add_le_add_right (by omega) 1

end PhysicalPnp.ParityGuardVerifier
