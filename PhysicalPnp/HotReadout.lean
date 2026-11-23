import PhysicalPnp.ParsimoniousCNF
import PhysicalPnp.WarmReadout

/-! The exact normalization can encode every accepting witness even when the
thermal law is arbitrarily close to uniform and rejection proposals usually succeed. -/

namespace PhysicalPnp.HotReadout

open Std.Sat

variable {A : Type*} [Fintype A]

/-- An individual defect passes all but one of q possible digits. -/
def fugacity (q : ℕ) : ℚ := ((q-1 : ℕ) : ℚ) / q

def tickets (q C e : ℕ) := (q-1)^e * q^(C-e)

def numerator (E : A → ℕ) (C q : ℕ) := ∑ a, tickets q C (E a)

theorem fugacity_eq {q : ℕ} (pos : 0<q) : fugacity q = 1-1/(q:ℚ) := by
  have hq : (q:ℚ) ≠ 0 := by exact_mod_cast pos.ne'
  rw [fugacity, Nat.cast_sub (by omega : 1≤q), Nat.cast_one]
  field_simp

theorem fugacity_mem {q : ℕ} (pos : 0<q) : fugacity q ∈ Set.Icc (0:ℚ) 1 := by
  constructor
  · unfold fugacity; positivity
  · rw [fugacity_eq pos]
    exact sub_le_self _ (by positivity)

theorem tickets_le {e C : ℕ} (he : e≤C) (q : ℕ) : tickets q C e ≤ q^C := by
  calc
    _ ≤ q^e * q^(C-e) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le ..) _)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le he]

theorem tickets_eq {e C q : ℕ} (he : e≤C) (hq : 0<q) :
    (tickets q C e : ℚ) = fugacity q ^ e * (q:ℚ)^C := by
  rw [show C = (C-e)+e from (Nat.sub_add_cancel he).symm, tickets, Nat.add_sub_cancel, fugacity]
  push_cast
  rw [pow_add, div_pow]
  have hn : (q:ℚ)^e ≠ 0 := by exact_mod_cast (pow_pos hq e).ne'
  field_simp
  ring

theorem numerator_eq (E : A → ℕ) {C q : ℕ} (bound : ∀ a, E a ≤ C) (hq : 0<q) :
    (numerator E C q : ℚ) = Gibbs.partition E (fugacity q) * (q:ℚ)^C := by
  simp only [numerator, Nat.cast_sum, Gibbs.partition, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => tickets_eq (bound a) hq

theorem ground_residue (E : A → ℕ) (C : ℕ) {q : ℕ} (hq : 0<q) :
    numerator E C q ≡ Fintype.card {a : A // E a = 0} [MOD q-1] := by
  classical
  have base : q ≡ 1 [MOD q-1] := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    simp [Nat.ModEq, Nat.add_mod]
  have term (a : A) : tickets q C (E a) ≡ (if E a = 0 then 1 else 0) [MOD q-1] := by
    by_cases h : E a = 0
    · simpa [h, tickets] using base.pow C
    · simpa only [if_neg h] using Nat.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_left (dvd_pow_self (q-1) h) (q^(C-E a)))
  have addTerms (S : Finset A) :
      (∑ a ∈ S, tickets q C (E a)) ≡ (∑ a ∈ S, if E a = 0 then 1 else 0) [MOD q-1] := by
    induction S using Finset.induction_on with
    | empty => rfl
    | @insert a S ha ih => simpa only [Finset.sum_insert ha] using (term a).add ih
  simpa [numerator, Fintype.card_subtype] using addTerms Finset.univ

/-- Counting violated clauses is an integer energy with unit cost per failed clause. -/
def violations {α : Type*} (f : CNF α) (a : α → Bool) : ℕ :=
  (f.filter fun c => !c.eval a).length

theorem violations_le {α : Type*} (f : CNF α) (a : α → Bool) : violations f a ≤ f.length :=
  List.length_filter_le ..

theorem violations_zero {α : Type*} (f : CNF α) (a : α → Bool) :
    violations f a = 0 ↔ f.eval a = true := by
  induction f with
  | nil => simp [violations]
  | cons c f ih =>
    cases hc : c.eval a <;> simp_all [violations, hc]

/-- The extra k bits let the preparation approach uniformity at any requested dyadic rate. -/
def bits (w k C : ℕ) := w+k+C+2

def radix (w k C : ℕ) := 2 ^ bits w k C

theorem radix_large (w k C : ℕ) : 2^(w+1) ≤ radix w k C - 1 := by
  have a : 2^(w+2) ≤ radix w k C := Nat.pow_le_pow_right (by decide) (by unfold bits; omega)
  rw [show w+2=(w+1)+1 by omega, pow_succ] at a
  have : 0<2^(w+1) := by positivity
  omega

theorem radix_cooling (w k C : ℕ) : 2^(k+1)*(C+1) ≤ radix w k C := by
  have c := Nat.lt_two_pow_self (n := C)
  calc
    _ ≤ 2^(k+1)*2^C := Nat.mul_le_mul_left _ c
    _ = 2^((k+1)+C) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold bits; omega)

/-- Exact zero-energy count from the low residue of the high-temperature normalization. -/
theorem verifier_count (V : Machine) (x : Word) (w t k : ℕ) (total : Thermal.TotalAt V x w t) :
    let f := ParsimoniousCNF.verifierCNF V x w t
    let q := radix w k f.length
    numerator (violations f) f.length q % (q-1) = Fintype.card (Thermal.AcceptingCertificates V x w t) := by
  dsimp only
  let f := ParsimoniousCNF.verifierCNF V x w t
  let q := radix w k f.length
  have hr := ground_residue (violations f) f.length (q := q) (by unfold q radix; positivity)
  have ground : Fintype.card {a // violations f a = 0} = Fintype.card (ParsimoniousCNF.Models f) :=
    Fintype.card_congr (Equiv.subtypeEquivRight (violations_zero f))
  rw [ground, ParsimoniousCNF.model_count V x w t total] at hr
  change _ % (q-1) = Fintype.card (Thermal.AcceptingCertificates V x w t) % (q-1) at hr
  apply hr.trans (Nat.mod_eq_of_lt ?_)
  have le := Fintype.card_subtype_le
    (fun c : Thermal.Certificate w => (V.run (V.initial x (Thermal.word c)) t).control = .halt true)
  have hc := Thermal.certificate_count w
  have large := radix_large w k f.length
  change Fintype.card (Thermal.AcceptingCertificates V x w t) < q-1
  change Fintype.card (Thermal.AcceptingCertificates V x w t) ≤ _ at le
  change 2^(w+1) ≤ q-1 at large
  omega

def residueLanguage (V : Machine) (s p : Polynomial ℕ) (k : ℕ) : Language := fun x =>
  let w := s.eval x.length
  let f := ParsimoniousCNF.verifierCNF V x w (p.eval x.length)
  let q := radix w k f.length
  decide (0 < numerator (violations f) f.length q % (q-1))

theorem p_equals_np_iff_hot_residue (k : ℕ) :
    PEqualsNP ↔ ∀ (V : Machine) (s p : Polynomial ℕ),
      (∀ x, Thermal.TotalAt V x (s.eval x.length) (p.eval x.length)) → InP (residueLanguage V s p k) := by
  have same (V : Machine) (s p : Polynomial ℕ)
      (h : ∀ x, Thermal.TotalAt V x (s.eval x.length) (p.eval x.length)) :
      residueLanguage V s p k = Thermal.prediction V s p := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [Thermal.prediction_iff V s p x (h x)]
    simp only [residueLanguage, decide_eq_true_eq, verifier_count V x _ _ k (h x), Fintype.card_pos_iff]
    constructor
    · rintro ⟨c,ok⟩
      exact ⟨Thermal.word c, Thermal.word_bound c, ok⟩
    · rintro ⟨z,bound,ok⟩
      exact ⟨Thermal.encodeWord z bound, by simpa using ok⟩
  rw [Thermal.p_equals_np_iff_thermal_prediction]
  exact ⟨fun solve V s p h => (same V s p h).symm ▸ solve V s p h,
    fun solve V s p h => same V s p h ▸ solve V s p h⟩

end PhysicalPnp.HotReadout
