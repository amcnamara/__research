import PhysicalPnp.IsingImprovement
import PhysicalPnp.SignedCutField

/-! Infinitesimal signed-total-variation stability on the actual verifier layout.
A yes word admits a downhill direction at every amplitude and every sufficiently
accurate negative rational record yields an actual accepting verifier witness. -/

namespace PhysicalPnp.IsingDirectionalStability

open LocalReferenceSpin (Formula)
open IsingImprovement (graph reference weight)
open IsingTwoTrackVerifier (order)
open IsingPatchLayout (Spin Bond)
open SignedCutField (InBand)
open SignedCutCoarea (threshold)

def potential (F : Formula d) {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (u : Spin (order F)→K) := SignedCutCoarea.variation (graph F) (reference F) u

def lowest (F : Formula d) : ℤ := if 0<Fintype.card (ParsimoniousCNF.Models F) then -2 else 0

theorem best_cut (F : Formula d) : (∀ S, lowest F≤weight F S) ∧ ∃ S,weight F S=lowest F := by
  unfold lowest
  split_ifs with positive
  · obtain ⟨a⟩ := Fintype.card_pos_iff.mp positive
    exact ⟨IsingImprovement.weight_lower F,IsingImprovement.cutOfModel F a,IsingImprovement.cutOfModel_weight F a⟩
  · have no : ¬∃ S,weight F S<0 := fun h => positive (Fintype.card_pos_iff.mpr ((IsingImprovement.cuts_iff F).mp h))
    refine ⟨fun S => le_of_not_gt (fun low => no ⟨S,low⟩),fun _ => false,?_⟩
    simp [weight,SignedCut.weight,SignedCut.crosses]

theorem minimum (F : Formula d) {r : ℝ} (positive : 0<r) :
    (∀ u,InBand r u → r*(lowest F:ℝ)≤potential F u) ∧
      ∃ u,InBand r u ∧ potential F u=r*(lowest F:ℝ) :=
  SignedCutField.minimum (graph F) (reference F) (lowest F) (best_cut F).1 (best_cut F).2 positive

def Downhill (F : Formula d) (r : ℝ) := ∃ u, InBand r u ∧ potential F u<0

theorem downhill_iff (F : Formula d) {r : ℝ} (positive : 0<r) :
    Downhill F r ↔ Nonempty (ParsimoniousCNF.Models F) := by
  obtain ⟨lower,⟨v,band,hit⟩⟩ := minimum F positive
  by_cases yes : 0<Fintype.card (ParsimoniousCNF.Models F)
  · have neg : potential F v<0 := by rw [hit]; simp [lowest,yes,positive]
    exact ⟨fun _ => Fintype.card_pos_iff.mp yes,fun _ => ⟨v,band,neg⟩⟩
  · refine ⟨fun ⟨u,hu,low⟩ => ?_,fun model => False.elim (yes (Fintype.card_pos_iff.mpr model))⟩
    have bound := lower u hu
    simp [lowest,yes] at bound
    exact False.elim (not_lt_of_ge bound low)

theorem verifier_minimum (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) {r : ℝ} (pos : 0<r) :
    let F := ParsimoniousCNF.verifierCNF V x w t
    let target : ℝ := if 0<Fintype.card (Thermal.AcceptingCertificates V x w t) then -2*r else 0
    (∀ u,InBand r u → target≤potential F u) ∧ ∃ u,InBand r u ∧ potential F u=target := by
  dsimp only
  have h := minimum (ParsimoniousCNF.verifierCNF V x w t) pos
  rw [lowest,ParsimoniousCNF.model_count V x w t total] at h
  split_ifs at h ⊢ <;> simpa [mul_comm] using h

theorem all_amplitudes (F : Formula d) :
    (∀ r : ℝ,0<r → Downhill F r) ↔ Nonempty (ParsimoniousCNF.Models F) := by
  exact ⟨fun h => (downhill_iff F zero_lt_one).mp (h 1 zero_lt_one),fun h _ pos => (downhill_iff F pos).mpr h⟩

/-- The decider reads the ordinary binary word. The class statement gives it
neither an oracle for analog directions nor real parameters as advice. -/
theorem p_equals_np_iff_downhill : PEqualsNP ↔ ∀ (V : Machine) (w t : Polynomial ℕ),
    (∀ x,Thermal.TotalAt V x (w.eval x.length) (t.eval x.length)) →
    ∃ L : Language,InP L ∧ ∀ x,L x=true ↔ ∀ r : ℝ,0<r →
      Downhill (ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)) r := by
  have matchWord (V : Machine) (w t : Polynomial ℕ) (x : Word) :
      IsingImprovement.language V w t x=true ↔ ∀ r : ℝ,0<r →
      Downhill (ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)) r := by
    rw [all_amplitudes,IsingImprovement.language,decide_eq_true_eq,IsingImprovement.cuts_iff]
  rw [IsingImprovement.p_equals_np_iff_improvement]
  constructor
  · intro solve V w t total
    exact ⟨_,solve V w t total,matchWord V w t⟩
  · intro solve V w t total
    obtain ⟨L,fast,accept⟩ := solve V w t total
    have same : L=IsingImprovement.language V w t := funext fun x =>
      Bool.eq_iff_iff.mpr ((accept x).trans (matchWord V w t x).symm)
    exact same ▸ fast

def decode (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t)
    (u : Spin (order (ParsimoniousCNF.verifierCNF V x w t))→ℚ) : Option (Thermal.AcceptingCertificates V x w t) :=
  let F := ParsimoniousCNF.verifierCNF V x w t
  (SignedCutField.scan (graph F) (reference F) u).bind fun p => IsingImprovement.tryCertificate V x w t total (threshold u p)

theorem decode_negative (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t)
    (v : Spin (order (ParsimoniousCNF.verifierCNF V x w t))→ℚ) (band : InBand 1 v)
    (negative : potential (ParsimoniousCNF.verifierCNF V x w t) v<0) :
    ∃ c,decode V x w t total v=some c := by
  let F := ParsimoniousCNF.verifierCNF V x w t
  exact SignedCutField.checked_scan (graph F) (reference F) v (IsingImprovement.tryCertificate V x w t total)
    (fun S => (IsingImprovement.tryCertificate_iff V x w t total S).mpr) band negative

theorem decode_robust (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t)
    (ideal record : Spin (order (ParsimoniousCNF.verifierCNF V x w t))→ℚ) (band : InBand 1 record) (ε : ℚ)
    (noise : ∀ i,|record i-ideal i|≤ε) :
    let F := ParsimoniousCNF.verifierCNF V x w t
    potential F ideal+2*(Fintype.card (Bond (order F)):ℚ)*ε<0 → ∃ c,decode V x w t total record=some c := by
  dsimp only
  intro margin
  let F := ParsimoniousCNF.verifierCNF V x w t
  have err := (abs_le.mp (SignedCutField.stable (graph F) (reference F) ideal record ε noise)).2
  apply decode_negative V x w t total record band
  change potential F record-potential F ideal≤_ at err
  linarith only [margin,err]

/-- Recover the same word encoded by an imperfect full readout of the
canonical witness configuration. The threshold has a fixed half-unit margin. -/
theorem read_certificate (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t)
    (c : Thermal.AcceptingCertificates V x w t)
    (u : Spin (order (ParsimoniousCNF.verifierCNF V x w t))→ℚ)
    (close : ∀ i,|u i-SignedCutCoarea.bitField (IsingImprovement.cutOfCertificate V x w t total c) i|<1/2) :
    IsingImprovement.tryCertificate V x w t total (threshold u (1/2))=some c := by
  rw [SignedCutField.threshold_half _ _ close]
  let mask := IsingImprovement.cutOfCertificate V x w t total c
  have better : weight _ mask<0 := by rw [IsingImprovement.certificate_weight]; decide
  unfold IsingImprovement.tryCertificate
  rw [dif_pos better,IsingImprovement.certificate_roundtrip]

end PhysicalPnp.IsingDirectionalStability
