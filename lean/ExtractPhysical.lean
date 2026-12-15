import ExtractDelivery

/-! An ordinary deterministic polynomial public printer suffices. The
physical reader can have only a conditional first moment. The simulation
pays the maximum of the time to halt and access delays before applying
any polynomial overhead. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section

namespace Loop.Prepared
open Schedule Source Machine Circuit Filter Topology

variable (P C : Code) (V : View) {n : ℕ} (F : Form (Fin n)) (E : Tag)

def running (t : ℕ) : ℝ :=
  𝔼 a, ind (Print.unique F E a) * (𝔼 w : Bits t, ind (physical C V F a t w = none))

def Effective (W : ℕ → ℕ) : Prop :=
  ∀ N, 3 ≤ N → ∀ G : Form (Fin N), Ordered G →
    ∀ a d i j k, panel P (Print.public G a) (W N) d i j k = some (V N G a d i j k)

def Performance (c : ℕ) (D B : ℕ → ℕ) : Prop :=
  ∀ N, 3 ≤ N → c ≤ N → ∀ G : Form (Fin N), Ordered G → (∃ x, Models G x) →
    (∃ a : ℝ, (1+1/(D N:ℝ))/2 ≤ a ∧
      Tendsto (fun t => credit C V G E t / Print.weight G E) atTop (𝓝 a)) ∧
    (∃ b : ℝ, b ≤ B N ∧ HasSum (fun t => running C V G E t / Print.weight G E) b)

theorem running_nn (t : ℕ) : 0 ≤ running C V F E t :=
  expect_nonneg fun _ _ => mul_nonneg (ind_nn _) (expect_nonneg fun _ _ => ind_nn _)

theorem debt_nn (t : ℕ) : 0 ≤ debt P C V F E t :=
  expect_nonneg fun _ _ => mul_nonneg (ind_nn _) (expect_nonneg fun _ _ => ind_nn _)

theorem ceiling (t : ℕ) : debt P C V F E t ≤ Print.weight F E := by
  apply expect_le_expect
  intro a _
  apply mul_le_of_le_one_right (ind_nn _)
  exact expect_le univ_nonempty fun _ _ => ind_le _

theorem settled {W : ℕ → ℕ} (hp : Effective P V W) (hn : 3 ≤ n) (ho : Ordered F)
    (t : ℕ) (ht : W n ≤ t) : debt P C V F E t = running C V F E t := by
  have ok (a : Bits (Print.answer n)) (w : Bits t) :
      Fetch.reached C (V n F a) (panel P (Print.public F a) t) (Layout.extend w) t := by
    intro i _ _ _
    exact improves P _ ht _ _ _ _ _ (hp _ hn F ho a _ _ _ _)
  simp only [debt,owed,ok,not_true_eq_false,or_false,running]

theorem initial (t : ℕ) : HasSum (fun i : ℕ => ind (i < t)) (t : ℝ) := by
  have h : HasSum (fun i : ℕ => ind (i < t)) (∑ i ∈ range t, ind (i < t)) :=
    hasSum_sum_of_ne_finset_zero fun i hi => ind_no (by simpa using hi)
  rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun _ hi => ind_yes (mem_range.mp hi))] at h
  simpa using h

theorem combine {W B D : ℕ → ℕ} (hp : Effective P V W) {c : ℕ}
    (h : Performance C V E c D B) : Delivery P C V E c D (fun n => B n + W n) := by
  intro m hm hc G ho hx
  obtain ⟨ha,b,hb,hb'⟩ := h m hm hc G ho hx
  refine ⟨ha,?_⟩
  have hpos : 0 < Print.weight G E := by
    rw [Print.weight_eq]
    obtain ⟨x,hx⟩ := hx
    exact mass_pos E hm G ⟨x,mem_solutions.mpr hx⟩
  have hi := hb'.add (initial (W m))
  have le (t : ℕ) : debt P C V G E t / Print.weight G E ≤
      running C V G E t / Print.weight G E + ind (t < W m) := by
    by_cases ht : t < W m
    · rw [ind_yes ht]
      exact ((div_le_one hpos).mpr (ceiling P C V G E t)).trans
        (le_add_of_nonneg_left (div_nonneg (running_nn C V G E t) hpos.le))
    rw [ind_no ht,add_zero,settled P C V G E hp hm ho t (le_of_not_gt ht)]
  have hs := Summable.of_nonneg_of_le
    (fun i => div_nonneg (debt_nn P C V G E i) hpos.le) le hi.summable
  exact ⟨_,((hs.tsum_le_tsum le hi.summable).trans_eq hi.tsum_eq).trans
    (by push_cast; gcongr),hs.hasSum⟩

theorem physicalSearch (c : ℕ) (D B W : ℕ → ℕ)
    (hp : ∀ n, 3 ≤ n → c ≤ n → 0 < D n)
    (hd : Poly D) (hb : Poly B) (hw : Poly W) :
    ∃ T : SearchCode, ∃ d, Uniform T d ∧ Binary.Checked T d ∧
      ∀ V : View, Effective P V W → ∀ u : Odd.Multiplication,
        Performance C V (Odd.tag u) c D B → Binary.Recovers T := by
  obtain ⟨T,d,ht,hs,h⟩ := extraction P C c D _ hp hd (hb.add hw)
  exact ⟨T,d,ht,hs,fun V hv u he => h V u (combine P C V _ hv he)⟩

#print axioms combine
#print axioms physicalSearch
end Loop.Prepared
end
end PublicExtraction
