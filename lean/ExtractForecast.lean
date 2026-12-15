import ExtractTrials

/-! State the hypothesis on one uniform prefix without any reference to
the internal seed type or a chosen vote. Both event ratios charge exactly
the strings admitting one of the two extensions. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false


namespace Loop.Print
open Schedule Source Circuit Filter Topology

variable {n : ℕ}

variable (F : Form (Fin n)) (E : Tag) (C : Machine.Code)

def unique (a : Bits (answer n)) : Prop := ∃! b, permitted F E a b

def weight := 𝔼 a, ind (unique F E a)

def result (a : Bits (answer n)) (t : ℕ) (w : Bits t) :=
  C.out (public F a) (Layout.extend w) t

def correct (t : ℕ) : ℝ :=
  𝔼 a, ind (unique F E a) * (𝔼 w : Bits t,
    ind (∃ b, result F C a t w = some b ∧ permitted F E a b))

def running (t : ℕ) : ℝ :=
  𝔼 a, ind (unique F E a) * (𝔼 w : Bits t, ind (result F C a t w = none))

theorem reindex (f : Bits (answer n) → ℝ) :
    (𝔼 a, f a) = 𝔼 s, 𝔼 h, 𝔼 z, f (pins F (s,h,z)) := by
  rw [← pin_uniform F,expect_pair]
  simp_rw [expect_pair (A := Mask n) (B := Bit)]

theorem weight_eq : weight F E = mass (E.label n) (bucket (q := q n) (solutions F)) := by
  rw [weight,reindex F]
  simp only [unique,forced_trial,Fintype.expect_const,mass]

theorem result_eq (s : History n) (h : Mask n) (z : Bit) (t : ℕ) (w : Bits t) :
    result F C (pins F (s,h,z)) t w = (reader C).run (question F s h z) t w := by
  rw [result,same_bus]
  rfl

theorem correct_eq (t : ℕ) :
    correct F E C t =
      (reader C).wins (question F) (E.label n) (bucket (solutions F)) t := by
  rw [correct,reindex F,Reader.wins]
  apply expect_congr rfl
  intro s _
  apply expect_congr rfl
  intro h _
  simp only [unique,forced_trial,result_eq,← mul_expect]
  by_cases hf : Forced (E.label n) (bucket (solutions F) s) h
  · simp only [ind_yes hf,one_mul]
    apply expect_congr rfl
    intro z _
    apply expect_congr rfl
    intro w _
    congr 1
    apply propext
    constructor
    · rintro ⟨b,ho,hb⟩
      obtain ⟨x,hx,he⟩ := (available F E s h z b).mp hb
      rw [ho,he,hf.2 x hx]
    · intro ho
      obtain ⟨x,hx⟩ := hf.1
      exact ⟨_,ho,(available F E s h z _).mpr ⟨x,hx,by rw [hf.2 x hx]⟩⟩
  · simp [hf]

theorem running_eq (t : ℕ) :
    running F E C t =
      (reader C).unfinished (question F) (E.label n) (bucket (solutions F)) t := by
  rw [running,reindex F,Reader.unfinished]
  simp only [unique,forced_trial,result_eq,← mul_expect]

#print axioms weight_eq
#print axioms correct_eq
#print axioms running_eq

/-- The pressure is on all sufficiently large satisfiable sources.
The means include every trial, instruction and precomputation from
the two printed strings. The clocks on every other string are free. -/
def Guarantees (c : ℕ) (D B : ℕ → ℕ) : Prop :=
  ∀ N, 3 ≤ N → c ≤ N → ∀ G : Form (Fin N), Ordered G → (∃ x, Models G x) →
    (∃ a : ℝ, (1+1/(D N:ℝ))/2 ≤ a ∧
      Tendsto (fun t => correct G E C t / weight G E) atTop (𝓝 a)) ∧
    (∃ b : ℝ, b ≤ B N ∧ HasSum (fun t => running G E C t / weight G E) b)

theorem exact_law (c : ℕ) (D B : ℕ → ℕ) :
    Guarantees E C c D B ↔ Ordinary (reader C) E c D B := by
  unfold Guarantees Ordinary
  simp_rw [correct_eq,running_eq,weight_eq]
  apply forall_congr'
  intro N
  constructor
  · intro hg hn hc G ho hm
    obtain ⟨x,hx⟩ := hm
    obtain ⟨hs,ht⟩ := hg hn hc G ho ⟨x,mem_solutions.mp hx⟩
    exact ⟨mass_pos E hn G ⟨x,hx⟩,hs,ht⟩
  · intro hg hn hc G ho hm
    obtain ⟨x,hx⟩ := hm
    have h := hg hn hc G ho ⟨x,mem_solutions.mpr hx⟩
    exact ⟨h.success,h.time⟩

/-- In this presentation the premise mentions only feasibility and
timing at a uniformly random public prefix. The program and all
prices are independent of the tag completion. -/
theorem extract (C : Machine.Code) (c : ℕ) (D B : ℕ → ℕ)
    (hp : ∀ n, 3 ≤ n → c ≤ n → 0 < D n) (hd : Poly D) (hb : Poly B) :
    ∃ T : SearchCode, ∃ d, Uniform T d ∧ Safe T ∧
      ∀ u : Odd.Multiplication, Guarantees (Odd.tag u) C c D B → Complete T := by
  obtain ⟨T,d,ht,hs,h⟩ := Odd.at_published_tag C c D B hp hd hb
  exact ⟨T,d,ht,hs,fun u hg => h u ((exact_law _ _ _ _ _).mp hg)⟩

#print axioms exact_law
#print axioms extract

end Loop.Print
end
end PublicExtraction
