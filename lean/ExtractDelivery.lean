import ExtractPrepare

/-! A published view may be an arbitrary semantic object. It is never a
runtime input to the search code. On the forced distribution pay the joint
survival time until the reader is done and its accessed cells have been
correctly printed. The proof uses a maximum, not an expectation of a power. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section

namespace Loop.Prepared
open Schedule Source Machine Circuit Filter Topology

abbrev View := ∀ n, Form (Fin n) → Bits (Print.answer n) → Bus

variable (P C : Code) (V : View) {n : ℕ} (F : Form (Fin n)) (E : Tag)

def physical (a : Bits (Print.answer n)) (t : ℕ) (w : Bits t) :=
  C.out (V n F a) (Layout.extend w) t

def owed (a : Bits (Print.answer n)) (t : ℕ) (w : Bits t) : Prop :=
  physical C V F a t w = none ∨
    ¬Fetch.reached C (V n F a) (panel P (Print.public F a) t) (Layout.extend w) t

def credit (t : ℕ) : ℝ :=
  𝔼 a, ind (Print.unique F E a) * (𝔼 w : Bits t,
    ind (∃ b, physical C V F a t w = some b ∧ Print.permitted F E a b))

def debt (t : ℕ) : ℝ :=
  𝔼 a, ind (Print.unique F E a) * (𝔼 w : Bits t, ind (owed P C V F a t w))

/-- Charge by the joint survival probability on the original law.
The output event uses the actual physical reader, even when the printer
has not yet run long enough to reproduce that path. -/
def Delivery (c : ℕ) (D B : ℕ → ℕ) : Prop :=
  ∀ N, 3 ≤ N → c ≤ N → ∀ G : Form (Fin N), Ordered G → (∃ x, Models G x) →
    (∃ a : ℝ, (1+1/(D N:ℝ))/2 ≤ a ∧
      Tendsto (fun t => credit C V G E t / Print.weight G E) atTop (𝓝 a)) ∧
    (∃ b : ℝ, b ≤ B N ∧ HasSum (fun t => debt P C V G E t / Print.weight G E) b)

theorem here (s : History n) (h : Mask n) (z : Bit) (t : ℕ) (w : Bits t)
    (ok : ¬ owed P C V F (Print.pins F (s,h,z)) t w) :
    (reader P C).run (question F s h z) t w =
      physical C V F (Print.pins F (s,h,z)) t w := by
  obtain ⟨_,h₁⟩ := not_or.mp ok
  rw [Print.same_bus] at h₁
  exact Fetch.coincides C _ (not_not.mp h₁)

theorem still (t : ℕ) :
    (reader P C).unfinished (question F) (E.label n) (bucket (solutions F)) t ≤ debt P C V F E t := by
  rw [debt,Print.reindex F,Reader.unfinished]
  simp only [Print.unique,Print.forced_trial,← mul_expect]
  apply expect_le_expect
  intro s _
  apply expect_le_expect
  intro h _
  apply mul_le_mul_of_nonneg_left _ (ind_nn _)
  apply expect_le_expect
  intro z _
  apply expect_le_expect
  intro w _
  apply ind_mono
  intro he
  by_contra ho
  exact ho (Or.inl ((here P C V F s h z t w ho).symm.trans he))

theorem wins (t : ℕ) : credit C V F E t ≤
    (reader P C).wins (question F) (E.label n) (bucket (solutions F)) t + debt P C V F E t := by
  rw [credit,debt,Print.reindex F,Print.reindex F,Reader.wins]
  simp only [Print.unique,Print.forced_trial,← mul_expect,← expect_add_distrib,← mul_add]
  apply expect_le_expect
  intro s _
  apply expect_le_expect
  intro h _
  by_cases hf : Forced (E.label n) (bucket (solutions F) s) h
  · simp only [ind_yes hf,one_mul,← expect_add_distrib]
    apply expect_le_expect
    intro z _
    apply expect_le_expect
    intro w _
    by_cases hu : owed P C V F (Print.pins F (s,h,z)) t w
    · rw [ind_yes hu]
      exact le_trans (ind_le _) (le_add_of_nonneg_left (ind_nn _))
    apply le_trans _ (le_add_of_nonneg_right (ind_nn _))
    apply ind_mono
    rintro ⟨b,hb,hg⟩
    obtain ⟨x,hx,he⟩ := (Print.available F E s h z b).mp hg
    rw [here P C V F s h z t w hu,hb,he,hf.2 x hx]
  · simp [hf]

#print axioms still
#print axioms wins

theorem recoverLaw {c : ℕ} {D B : ℕ → ℕ} (hd : Delivery P C V E c D B) :
    Ordinary (reader P C) E c D B := by
  intro m hm hc G ho hg
  obtain ⟨x,hx⟩ := hg
  obtain ⟨⟨a,ha,ha'⟩,b,hb,hb'⟩ := hd m hm hc G ho ⟨x,mem_solutions.mp hx⟩
  have hmass := mass_pos E hm G ⟨x,hx⟩
  obtain ⟨v,hv⟩ := (reader P C).success_limit (question G) (E.label m)
    (bucket (solutions G))
  have hi := hv.add hb'.summable.tendsto_atTop_zero
  rw [add_zero] at hi
  refine ⟨hmass,⟨v,ha.trans (le_of_tendsto_of_tendsto' ha' hi ?_),hv⟩,?_⟩
  · intro t
    dsimp only [Reader.stopped]
    rw [Print.weight_eq,← add_div]
    exact div_le_div_of_nonneg_right (wins P C V G E t) hmass.le
  · have le (t : ℕ) : (reader P C).tail (question G) (E.label m) (bucket (solutions G)) t
        ≤ debt P C V G E t / Print.weight G E := by
      rw [Reader.tail,Print.weight_eq]
      exact div_le_div_of_nonneg_right (still P C V G E t) hmass.le
    have hs := Summable.of_nonneg_of_le
      ((reader P C).tail_nn (question G) (E.label m) (bucket (solutions G))) le hb'.summable
    exact ⟨_,((hs.tsum_le_tsum le hb'.summable).trans_eq hb'.tsum_eq).trans hb,hs.hasSum⟩

/-- The compiled code is chosen before the target presentation V.
No part of V, its format, or its recognition predicate is an input to T. -/
theorem extraction (c : ℕ) (D B : ℕ → ℕ)
    (hp : ∀ n, 3 ≤ n → c ≤ n → 0 < D n) (hd : Poly D) (hb : Poly B) :
    ∃ T : SearchCode, ∃ d, Uniform T d ∧ Binary.Checked T d ∧
      ∀ (V : View) (u : Odd.Multiplication),
        Delivery P C V (Odd.tag u) c D B → Binary.Recovers T := by
  obtain ⟨e,he⟩ := joint_bound hd hb
  obtain ⟨T,d,ht,hs,hc⟩ := Circuit.compile (caller P C) c e
  refine ⟨T,d,ht,Binary.checked ht hs,?_⟩
  intro V u h
  have h₀ := hc (Odd.tag u) (subsume hp he (recoverLaw P C V _ h))
  exact fun _ _ G => Binary.half T h₀ ht.1 G

#print axioms recoverLaw
#print axioms extraction

end Loop.Prepared
end
end PublicExtraction
