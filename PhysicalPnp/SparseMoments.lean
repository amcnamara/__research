import PhysicalPnp.ParityQueries
import Mathlib.Algebra.Polynomial.ofFn
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Domain

/-! Uniform polynomially many explicit parity masks detect a witness set under a cardinality promise.
Bits of polynomial power sums are parity replies to ordinary masks. -/

namespace PhysicalPnp.SparseMoments

open Polynomial

/-- Coefficients on distinct labels are determined by the first card(s) power sums
over any integral domain. Subtracting a multiple of adjacent moments removes one label. -/
theorem moments_determine {A K : Type*} [CommRing K] [IsDomain K] (key : A → K)
    (distinct : Function.Injective key) (s : Finset A) (w : A → K)
    (zero : ∀ j<s.card, ∑ x ∈ s, w x*(key x)^j = 0) : ∀ x ∈ s, w x=0 := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp
  | @insert a s ha ih =>
    have size := Finset.card_insert_of_not_mem ha
    have tail := ih (fun x => w x*(key x-key a)) (by
      intro j hj
      calc
        _ = ∑ x ∈ insert a s, (w x*(key x-key a))*(key x)^j := by simp [ha]
        _ = (∑ x ∈ insert a s, w x*(key x)^(j+1)) -
              (∑ x ∈ insert a s, w x*(key x)^j)*key a := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro x _
          rw [pow_succ]
          ring
        _ = 0 := by rw [zero (j+1) (by omega), zero j (by omega)]; simp)
    have rest (x) (hx : x ∈ s) : w x=0 :=
      (mul_eq_zero.mp (tail x hx)).resolve_right (sub_ne_zero.mpr fun e => ha (distinct e ▸ hx))
    have all := zero 0 (by omega)
    have first : w a=0 := by simpa [Finset.sum_insert ha, Finset.sum_eq_zero rest] using all
    exact fun x hx => (Finset.mem_insert.mp hx).elim (fun e => e ▸ first) (rest x)

abbrev Bits (d : ℕ) := Fin d → Bool
abbrev Key := Polynomial (ZMod 2)

/-- Squaring a coefficient polynomial in characteristic two only changes exponents. -/
theorem square_coeff (p : Key) (k : ℕ) :
    (p^2).coeff k = if 2 ∣ k then p.coeff (k/2) else 0 := by
  have squareBit : ∀ b : ZMod 2, b^2=b := by decide
  rw [← expand_char 2 p, coeff_map, coeff_expand (by decide : 0<2), frobenius_def, squareBit]

def encode {d} (x : Bits d) : Key := ofFn d (fun i => if x i then 1 else 0)

theorem encode_injective {d} : Function.Injective (@encode d) := by
  intro x y eq
  have same := injective_ofFn d eq
  funext i
  have h := congrFun same i
  cases a : x i <;> cases b : y i <;> simp [a,b] at h ⊢

private theorem encode_degree {d} (x : Bits d) : (encode x).natDegree ≤ d := by
  cases d with
  | zero => simp [encode]
  | succ d => exact (ofFn_natDegree_lt (n := d+1) (by omega) _).le

noncomputable def mask (d j k : ℕ) : Finset (Bits d) :=
  Finset.univ.filter fun x => ((encode x)^j).coeff k ≠ 0

/-- Each coefficient is one physical parity-mask response. -/
theorem mask_reply {d} (s : Finset (Bits d)) (j k : ℕ) :
    ParityQueries.reply s (mask d j k) = true ↔ (∑ x ∈ s, (encode x)^j).coeff k ≠ 0 := by
  have bit : ∀ b : ZMod 2, (if b≠0 then (1:ZMod 2) else 0) = b := by decide
  have count : (∑ x ∈ s, (encode x ^ j).coeff k) = ((s ∩ mask d j k).card : ZMod 2) := calc
    _ = ∑ x ∈ s, if (encode x ^ j).coeff k ≠ 0 then (1:ZMod 2) else 0 :=
      Finset.sum_congr rfl fun x _ => (bit _).symm
    _ = ∑ _ ∈ s.filter (fun x => (encode x ^ j).coeff k ≠ 0), (1:ZMod 2) := (Finset.sum_filter ..).symm
    _ = _ := by simp [mask, Finset.inter_filter]
  rw [finset_sum_coeff, count]
  simp only [ParityQueries.reply, decide_eq_true_eq, ne_eq, ZMod.natCast_zmod_eq_zero_iff_dvd,
    Nat.dvd_iff_mod_eq_zero]
  omega

/-- r(1+dr) predetermined mask measurements decide nonemptiness under the r-witness promise.
The label polynomial keeps the construction independent of an irreducible-polynomial choice. -/
theorem sparse_detect {d r} (s : Finset (Bits d)) (few : s.card ≤ r) :
    s.Nonempty ↔ ∃ (j : Fin r) (k : Fin (d*r+1)), ParityQueries.reply s (mask d j k) = true := by
  constructor
  · rintro ⟨a,ha⟩
    have nonzero : ∃ j < s.card, (∑ x ∈ s, (encode x)^j) ≠ 0 := by
      apply Classical.byContradiction
      intro no
      push_neg at no
      have h := moments_determine (@encode d) encode_injective s (fun _ => 1)
        (fun j hj => by simpa using no j hj) a ha
      exact one_ne_zero h
    obtain ⟨j,hj,nonzero⟩ := nonzero
    have nonzeroCoeff : ∃ k, (∑ x ∈ s, (encode x)^j).coeff k ≠ 0 := by
      apply Classical.byContradiction
      intro none
      push_neg at none
      exact nonzero (Polynomial.ext fun k => by simp [none k])
    obtain ⟨k,hk⟩ := nonzeroCoeff
    have fit : k < d*r+1 := by
      apply Classical.byContradiction
      intro notFit
      have high : d*r+1 ≤ k := Nat.le_of_not_gt notFit
      apply hk
      rw [finset_sum_coeff]
      apply Finset.sum_eq_zero
      intro x _
      apply coeff_eq_zero_of_natDegree_lt
      have step := (@natDegree_pow_le _ _ (encode x) j).trans
        (Nat.mul_le_mul (show j≤r by omega) (encode_degree x))
      rw [Nat.mul_comm r d] at step
      omega
    exact ⟨⟨j,hj.trans_le few⟩,⟨k,fit⟩,(mask_reply s j k).mpr hk⟩
  · rintro ⟨j,k,h⟩
    apply Classical.byContradiction
    intro empty
    simp [Finset.not_nonempty_iff_eq_empty.mp empty, ParityQueries.reply] at h

/-- Stop on the first nonzero coefficient, using the existing adaptive reader. -/
noncomputable def bank (d r : ℕ) : List (Finset (Bits d)) :=
  (List.ofFn fun j : Fin r => List.ofFn fun k : Fin (d*r+1) => mask d j k).flatten

theorem bank_length (d r : ℕ) : (bank d r).length = r*(d*r+1) := by
  simp [bank, List.length_flatten, List.map_ofFn, List.sum_ofFn]

theorem reader_correct {d r} (s : Finset (Bits d)) (few : s.card ≤ r) :
    ParityQueries.verdict (ParityQueries.scanMasks (bank d r)) s = true ↔ s.Nonempty := by
  rw [ParityQueries.scanMasks_correct, sparse_detect s few]
  constructor
  · rintro ⟨q,hq,hit⟩
    obtain ⟨row,hr,hq⟩ := List.mem_flatten.mp hq
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hq
    exact ⟨j,k,hit⟩
  · rintro ⟨j,k,hit⟩
    exact ⟨_,List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,List.mem_ofFn.mpr ⟨k,rfl⟩⟩,hit⟩

end PhysicalPnp.SparseMoments
