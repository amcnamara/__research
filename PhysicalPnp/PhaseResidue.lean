import PhysicalPnp.CubicEncoding
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Sum

/-! The low bits of the signed gap after removing the verifier compiler's
exact multiplier factor. Subsets refer to term occurrences, including duplicates. -/

namespace PhysicalPnp.PhaseResidue

open CubicEncoding

abbrev Selection {n : ℕ} (p : Phase (Fin n)) := Finset (Fin p.length)

def support {n} (p : Phase (Fin n)) (s : Selection p) : Finset (Fin n) :=
  s.biUnion fun i => (p.get i).toFinset

private def factor {n} (p : Phase (Fin n)) (a : Fin n → Bool) (i : Fin p.length) : ℤ :=
  if (p.get i).all a then -2 else 0

private theorem sign_product {n} (p : Phase (Fin n)) (a : Fin n → Bool) :
    sign (eval p a) = ∏ i, (1 + factor p a i) := by
  induction p with
  | nil => simp [sign]
  | cons t p ih =>
    rw [eval_cons, sign_xor, ih]
    have h : sign (t.all a) = 1 + factor (t::p) a (0 : Fin (p.length+1)) := by
      change sign (t.all a) = 1 + (if t.all a then (-2:ℤ) else 0)
      cases t.all a <;> decide
    rw [h]
    exact (Fin.prod_univ_succ (fun i : Fin (p.length+1) => 1 + factor (t::p) a i)).symm

private theorem product_selected {n} (p : Phase (Fin n)) (a : Fin n → Bool) (s : Selection p) :
    (∏ i ∈ s, factor p a i) =
      if ∀ v ∈ support p s, a v = true then (-2:ℤ)^s.card else 0 := by
  classical
  by_cases h : ∀ v ∈ support p s, a v = true
  · rw [if_pos h]
    calc
      _ = ∏ _ ∈ s, (-2:ℤ) := by
        apply Finset.prod_congr rfl
        intro i hi
        apply if_pos
        exact List.all_eq_true.mpr fun j hj =>
          h j (Finset.mem_biUnion.mpr ⟨i, hi, List.mem_toFinset.mpr hj⟩)
      _ = _ := by simp
  · rw [if_neg h]
    push_neg at h
    obtain ⟨j, hj, bad⟩ := h
    obtain ⟨i, hi, member⟩ := Finset.mem_biUnion.mp hj
    apply Finset.prod_eq_zero hi
    apply if_neg
    intro all
    have val := List.all_eq_true.mp all j (List.mem_toFinset.mp member)
    simp_all

private def pinnedEquiv {n} (u : Finset (Fin n)) :
    {a : Fin n → Bool // ∀ i ∈ u, a i = true} ≃ ({i : Fin n // i ∉ u} → Bool) where
  toFun a i := a.val i.val
  invFun a := ⟨fun i => if h : i ∈ u then true else a ⟨i,h⟩, fun i hi => by simp [hi]⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ u <;> simp [hi, a.property]
  right_inv a := by funext i; simp [i.property]

private theorem pinned_sum {n} (u : Finset (Fin n)) (w : ℤ) :
    (∑ a : Fin n → Bool, if ∀ i ∈ u, a i = true then w else 0) = w * 2^(n-u.card) := by
  have card := Fintype.card_congr (pinnedEquiv u)
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin,
    Fintype.card_coe] at card
  calc
    _ = w * ∑ a : Fin n → Bool, if ∀ i ∈ u, a i = true then (1:ℤ) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      split <;> simp_all
    _ = _ := by
      congr 1
      simpa [Fintype.card_subtype] using (congrArg (fun k : ℕ => (k:ℤ)) card)

/-- Expand each sign as one minus twice the indicator of a true monomial.
Exactly the coordinates in the union of the selected terms must be one. -/
theorem gap_expansion {n} (p : Phase (Fin n)) :
    gap p = ∑ s : Selection p, (-2:ℤ)^s.card * 2^(n-(support p s).card) := by
  unfold gap
  simp_rw [sign_product, Finset.prod_one_add, Finset.powerset_univ]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp_rw [product_selected]
  exact pinned_sum _ _

def touchedData {n} (d : ℕ) (p : Phase (Fin n)) (s : Selection p) :=
  (support p s).filter (fun i => i.val < d)

def touchedMultipliers {n} (d : ℕ) (p : Phase (Fin n)) (s : Selection p) :=
  (support p s).filter (fun i => d ≤ i.val)

def exponent {n} (d : ℕ) (p : Phase (Fin n)) (s : Selection p) :=
  (s.card - (touchedMultipliers d p s).card) + (d - (touchedData d p s).card)

def scaledTerm {n} (d : ℕ) (p : Phase (Fin n)) (s : Selection p) : ℤ :=
  (-1)^s.card * 2^exponent d p s

def Layout {n} (p : Phase (Fin n)) (d : ℕ) : Prop :=
  ∀ t ∈ p, ∃ m tail, t = m::tail ∧ d ≤ m.val ∧ ∀ i ∈ tail, i.val < d

private theorem high_le_selected {n d} (p : Phase (Fin n)) (layout : Layout p d) (s : Selection p) :
    (touchedMultipliers d p s).card ≤ s.card := by
  calc
    _ = ((touchedMultipliers d p s).image some).card :=
      (Finset.card_image_of_injective _ (Option.some_injective _)).symm
    _ ≤ (s.image fun i => (p.get i).head?).card := by
      apply Finset.card_le_card
      intro h hh
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hh
      obtain ⟨member, high⟩ := Finset.mem_filter.mp hv
      obtain ⟨i, hi, inside⟩ := Finset.mem_biUnion.mp member
      obtain ⟨y, tail, eq, _, small⟩ := layout _ (List.get_mem _ _)
      have inside' := List.mem_toFinset.mp inside
      rw [eq] at inside'
      rcases List.mem_cons.mp inside' with rfl | low
      · exact Finset.mem_image.mpr ⟨i, hi, by rw [eq]; rfl⟩
      · exact False.elim (Nat.not_lt_of_ge high (small v low))
    _ ≤ _ := Finset.card_image_le

private theorem low_le_data {n} (d : ℕ) (p : Phase (Fin n)) (s : Selection p) :
    (touchedData d p s).card ≤ d := by
  let j (i : touchedData d p s) : Fin d := ⟨i.val.val, (Finset.mem_filter.mp i.property).2⟩
  have inj : Function.Injective j := fun u v eq =>
    Subtype.ext (Fin.ext (congrArg (fun k : Fin d => k.val) eq))
  simpa using Fintype.card_le_of_injective j inj

private theorem split_card {n} (d : ℕ) (p : Phase (Fin n)) (s : Selection p) :
    (touchedData d p s).card + (touchedMultipliers d p s).card = (support p s).card := by
  simpa [touchedData, touchedMultipliers] using
    (Finset.filter_card_add_filter_neg_card_eq_card (s := support p s) (fun i => i.val < d))

theorem scaled_expansion {n d m} (p : Phase (Fin n)) (blocks : n = d+m) (layout : Layout p d) :
    gap p = (2:ℤ)^m * ∑ s : Selection p, scaledTerm d p s := by
  rw [gap_expansion, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have high := high_le_selected p layout s
  have low := low_le_data d p s
  have split := split_card d p s
  have lim := (support p s).card_le_univ
  rw [Fintype.card_fin] at lim
  have e : s.card + (n-(support p s).card) = m + exponent d p s := by
    unfold exponent
    omega
  rw [show (-2:ℤ) = (-1)*2 by decide, mul_pow, mul_assoc, ← pow_add, e, pow_add, scaledTerm]
  ring

/-- Only selected occurrences with scaled exponent strictly less than k can
affect the low k bits. This executable reference implementation scans subsets. -/
def candidates {n} (p : Phase (Fin n)) (d k : ℕ) : Finset (Selection p) :=
  Finset.univ.filter fun s => exponent d p s < k

def readBits {n} (p : Phase (Fin n)) (d k : ℕ) : ℤ :=
  (∑ s ∈ candidates p d k, scaledTerm d p s) % (2:ℤ)^k

private theorem sum_congr_mod {ι : Type*} (S : Finset ι) {b : ℤ} {f g : ι → ℤ}
    (h : ∀ i ∈ S, f i ≡ g i [ZMOD b]) : S.sum f ≡ S.sum g [ZMOD b] := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem truncated {n} (p : Phase (Fin n)) (d k : ℕ) :
    (∑ s : Selection p, scaledTerm d p s) % (2:ℤ)^k = readBits p d k := by
  unfold readBits candidates
  rw [Finset.sum_filter]
  apply sum_congr_mod
  intro s _
  by_cases keep : exponent d p s < k
  · rw [if_pos keep]
  · rw [if_neg keep, Int.modEq_zero_iff_dvd]
    exact dvd_mul_of_dvd_right (pow_dvd_pow (2:ℤ) (Nat.le_of_not_gt keep)) _

theorem cnf_scaled {n} (f : Std.Sat.CNF (Fin n)) :
    (∑ s : Selection (compile f), scaledTerm (n+LocalCNF.records f) (compile f) s) =
      (Fintype.card (ParsimoniousCNF.Models f) : ℤ) := by
  have h := scaled_expansion (m := LocalCNF.records f+1) (compile f)
    (d := n+LocalCNF.records f) (by rw [(compile_bounds f).1]; omega) (compile_layout f)
  rw [compile_gap] at h
  exact mul_left_cancel₀ (by positivity) h.symm

theorem cnf_low_bits {n} (f : Std.Sat.CNF (Fin n)) (k : ℕ) :
    readBits (compile f) (n+LocalCNF.records f) k =
      (Fintype.card (ParsimoniousCNF.Models f) : ℤ) % (2:ℤ)^k := by
  rw [← truncated, cnf_scaled]

theorem verifier_low_bits (V : Machine) (x : Word) (w t k : ℕ) (total : Thermal.TotalAt V x w t) :
    let f := ParsimoniousCNF.verifierCNF V x w t
    let d := HistoryCNF.variableCount (HistoryCNF.siteCount V) w (t+t+1) + LocalCNF.records f
    readBits (compile f) d k = (Fintype.card (Thermal.AcceptingCertificates V x w t) : ℤ) % (2:ℤ)^k := by
  dsimp only
  rw [cnf_low_bits, ParsimoniousCNF.model_count V x w t total]

theorem verifier_count (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) :
    let f := ParsimoniousCNF.verifierCNF V x w t
    let d := HistoryCNF.variableCount (HistoryCNF.siteCount V) w (t+t+1) + LocalCNF.records f
    readBits (compile f) d (w+1) = (Fintype.card (Thermal.AcceptingCertificates V x w t) : ℤ) := by
  dsimp only
  rw [verifier_low_bits V x w t (w+1) total]
  apply Int.emod_eq_of_lt (by positivity)
  have cap := Fintype.card_subtype_le
    (fun c : Thermal.Certificate w => (V.run (V.initial x (Thermal.word c)) t).control = .halt true)
  change Fintype.card (Thermal.AcceptingCertificates V x w t) ≤ Fintype.card (Thermal.Certificate w) at cap
  have size := Thermal.certificate_count w
  exact_mod_cast (show Fintype.card (Thermal.AcceptingCertificates V x w t) < 2^(w+1) by omega)

theorem parity_candidates {n d} (p : Phase (Fin n)) (layout : Layout p d) (s : Selection p) :
    s ∈ candidates p d 1 ↔ s.card = (touchedMultipliers d p s).card ∧
      (touchedData d p s).card = d := by
  have hi := high_le_selected p layout s
  have lo := low_le_data d p s
  simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and, exponent]
  omega

theorem parity_count {n} (p : Phase (Fin n)) (d : ℕ) :
    readBits p d 1 = ((candidates p d 1).card : ℤ) % 2 := by
  unfold readBits
  rw [pow_one]
  calc
    _ = (∑ _s ∈ candidates p d 1, (1:ℤ)) % 2 := by
      apply sum_congr_mod
      intro s hs
      have e := (Finset.mem_filter.mp hs).2
      change exponent d p s < 1 at e
      have eq : exponent d p s = 0 := by omega
      simpa [scaledTerm, eq] using Int.ModEq.pow s.card (show (-1:ℤ) ≡ 1 [ZMOD 2] by decide)
    _ = _ := by simp

/-- Finite-word arithmetic also keeps the accumulator at the requested precision. -/
def residueWord {n} (p : Phase (Fin n)) (d k : ℕ) : ZMod (2^k) :=
  ∑ s ∈ candidates p d k, (-1)^s.card * 2^exponent d p s

theorem word_value {n} (p : Phase (Fin n)) (d k : ℕ) :
    ((residueWord p d k).val : ℤ) = readBits p d k := by
  have cast : residueWord p d k =
      ((∑ s ∈ candidates p d k, scaledTerm d p s : ℤ) : ZMod (2^k)) := by
    simp [residueWord, scaledTerm]
  rw [cast, ZMod.val_intCast, readBits]
  norm_cast

private theorem support_mono {n} (p : Phase (Fin n)) {a b : Selection p} (h : a ⊆ b) :
    support p a ⊆ support p b := by
  intro x hx
  obtain ⟨i, hi, mem⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨i, h hi, mem⟩

private theorem high_union {n} (p : Phase (Fin n)) (d : ℕ) (a b : Selection p) :
    touchedMultipliers d p (a ∪ b) = touchedMultipliers d p a ∪ touchedMultipliers d p b := by
  have h : support p (a ∪ b) = support p a ∪ support p b := by
    ext i
    simp only [support, Finset.mem_biUnion, Finset.mem_union]
    aesop
  simp only [touchedMultipliers, h, Finset.filter_union]

/-- A checkable certificate for many parity candidates. Once the data are
covered, any extra terms from different multiplier groups can be toggled freely. -/
theorem interval_subset {n d} (p : Phase (Fin n)) (layout : Layout p d)
    (a b : Selection p) (covered : (touchedData d p a).card = d)
    (distinct : (touchedMultipliers d p b).card = b.card) :
    Finset.Icc a b ⊆ candidates p d 1 := by
  intro s hs
  obtain ⟨as', sb⟩ := Finset.mem_Icc.mp hs
  apply (parity_candidates p layout s).mpr
  constructor
  · have split := high_union p d s (b \ s)
    rw [Finset.union_sdiff_of_subset sb] at split
    have hi := Finset.card_union_le (touchedMultipliers d p s) (touchedMultipliers d p (b \ s))
    rw [← split, distinct] at hi
    have diff := high_le_selected p layout (b \ s)
    rw [Finset.card_sdiff sb] at diff
    have bound := high_le_selected p layout s
    have size := Finset.card_le_card sb
    omega
  · have low := low_le_data d p s
    have more := Finset.card_le_card (Finset.filter_subset_filter (fun i => i.val < d) (support_mono p as'))
    change (touchedData d p a).card ≤ (touchedData d p s).card at more
    omega

theorem interval_candidates {n d} (p : Phase (Fin n)) (layout : Layout p d)
    (a b : Selection p) (ab : a ⊆ b) (covered : (touchedData d p a).card = d)
    (distinct : (touchedMultipliers d p b).card = b.card) :
    2^(b.card-a.card) ≤ (candidates p d 1).card := by
  rw [← Finset.card_Icc_finset ab]
  exact Finset.card_le_card (interval_subset p layout a b covered distinct)

/-- Such a nontrivial interval cancels even over the integers. A single free
occurrence pairs selections of opposite parity without changing their exponent. -/
theorem interval_cancels {n d} (p : Phase (Fin n)) (layout : Layout p d)
    (a b : Selection p) (ab : a ⊆ b) (more : a.card < b.card)
    (covered : (touchedData d p a).card = d) (distinct : (touchedMultipliers d p b).card = b.card) :
    (∑ s ∈ Finset.Icc a b, scaledTerm d p s) = 0 := by
  have inj : Set.InjOn (a ∪ ·) (↑(b \ a).powerset) := by
    rintro u hu v hv (huv : a ⊔ u = a ⊔ v)
    rw [Finset.mem_coe, Finset.mem_powerset] at hu hv
    rw [← (Finset.disjoint_sdiff.mono_right hu : Disjoint a u).sup_sdiff_cancel_left, ←
      (Finset.disjoint_sdiff.mono_right hv : Disjoint a v).sup_sdiff_cancel_left, huv]
  rw [Finset.Icc_eq_image_powerset ab, Finset.sum_image inj]
  calc
    _ = (-1:ℤ)^a.card * ∑ u ∈ (b \ a).powerset, (-1:ℤ)^u.card := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      have sub := Finset.mem_powerset.mp hu
      have inside : a ∪ u ∈ Finset.Icc a b :=
        Finset.mem_Icc.mpr ⟨Finset.subset_union_left, Finset.union_subset ab (sub.trans Finset.sdiff_subset)⟩
      have member := interval_subset p layout a b covered distinct inside
      have lim := (Finset.mem_filter.mp member).2
      change exponent d p (a ∪ u) < 1 at lim
      have eq : exponent d p (a ∪ u) = 0 := by omega
      simp [scaledTerm, eq, Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right sub), pow_add]
    _ = _ := by
      have nonempty : (b \ a).Nonempty := Finset.card_pos.mp (by rw [Finset.card_sdiff ab]; omega)
      rw [Finset.sum_powerset_neg_one_pow_card_of_nonempty nonempty, mul_zero]

/-- One public input bit, twelve identical positive clauses, and at least 2048
distinct first-bit contributions. Verifying the two endpoint selections avoids
enumerating the power set of the fifty compiled monomial occurrences. -/
theorem repeated_units_interval :
    let f : Std.Sat.CNF (Fin 1) := List.replicate 12 [(0,true)]
    let d := 1+LocalCNF.records f
    ∃ a b : Selection (compile f), (Finset.Icc a b).card = 2048 ∧
      Finset.Icc a b ⊆ candidates (compile f) d 1 ∧
      (∑ s ∈ Finset.Icc a b, scaledTerm d (compile f) s) = 0 := by
  intro f
  intro d
  let a : Selection (compile f) := Finset.univ.filter fun i => i.val%2 = 1 ∧ i.val < 28
  let b : Selection (compile f) := Finset.univ.filter fun i => i.val%2 = 1
  have ab : a ⊆ b := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩
  have cover : (touchedData d (compile f) a).card = d := by decide +revert
  have distinct : (touchedMultipliers d (compile f) b).card = b.card := by decide +revert
  have size : 2^(b.card-a.card) = 2048 := by decide +revert
  have more : a.card < b.card := by decide +revert
  exact ⟨a, b, (Finset.card_Icc_finset ab).trans size, interval_subset _ (compile_layout f) a b cover distinct,
    interval_cancels _ (compile_layout f) a b ab more cover distinct⟩

theorem repeated_units_many :
    let f : Std.Sat.CNF (Fin 1) := List.replicate 12 [(0,true)]
    2048 ≤ (candidates (compile f) (1+LocalCNF.records f) 1).card := by
  obtain ⟨_, _, size, sub, _⟩ := repeated_units_interval
  simpa only [size] using Finset.card_le_card sub

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 60000 in
/-- Eight parity candidates in two contradictory unit clauses contribute zero
modulo two. The enumeration uses the ordinary compiler on the source CNF. -/
theorem contradictory_units :
    (candidates (compile ([[(0,true)], [(0,false)]] : Std.Sat.CNF (Fin 1))) 5 1).card = 8 := by
  decide

end PhysicalPnp.PhaseResidue
