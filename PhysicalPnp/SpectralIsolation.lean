import PhysicalPnp.ParityQueries
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! How many resolvable energy levels are needed to isolate a ground witness
for every possible feasible set? Settings are chosen before the set is known. -/

namespace PhysicalPnp.SpectralIsolation

variable {A : Type*} {t : ℕ}

/-- Each nonempty subset has a single witness strictly below the other members under some setting. -/
def Covers (e : Fin t → A → ℕ) (pool : Finset A) : Prop :=
  ∀ s ⊆ pool, s.Nonempty → ∃ (j : Fin t) (x : A), x ∈ s ∧ ∀ y ∈ s, y ≠ x → e j x < e j y

/-- When a unique lowest state is removed, the lower occupied level in that setting advances.
The sum of all remaining level ranges pays for at most one removal per unit. -/
theorem capacity (e : Fin t → A → ℕ) (pool : Finset A) (floor cap : Fin t → ℕ)
    (covers : Covers e pool) (bounds : ∀ i a, a ∈ pool → floor i ≤ e i a ∧ e i a ≤ cap i) :
    pool.card ≤ 1 + ∑ j, (cap j - floor j) := by
  classical
  induction pool using Finset.strongInductionOn generalizing floor with
  | _ s ih =>
    by_cases small : s.card ≤ 1
    · omega
    obtain ⟨i,x,hx,first⟩ := covers s (by rfl) (Finset.card_pos.mp (by omega))
    let next := Function.update floor i (floor i + 1)
    have subset := Finset.erase_subset x s
    have bounded (j y) (hy : y ∈ s.erase x) : next j ≤ e j y ∧ e j y ≤ cap j := by
      have ok := bounds j y (subset hy)
      refine ⟨?_,ok.2⟩
      by_cases same : j=i
      · subst j
        have strict := first y (subset hy) (Finset.mem_erase.mp hy).1
        simpa only [next,Function.update_self] using (bounds i x hx).1.trans_lt strict
      · simpa [next,Function.update_of_ne same] using ok.1
    have tail := ih (s.erase x) (Finset.erase_ssubset hx) next
      (fun u hu yes => covers u (hu.trans subset) yes) bounded
    have size := Finset.card_erase_of_mem hx
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (s.erase x).card by omega)
    have atI := (bounded i y hy).1.trans (bounded i y hy).2
    simp only [next,Function.update_self] at atI
    have charge : (∑ j, (cap j-floor j)) = (∑ j, (cap j-next j)) + 1 := by
      rw [← Finset.sum_erase_add Finset.univ (fun j => cap j-floor j) (Finset.mem_univ i),
        ← Finset.sum_erase_add Finset.univ (fun j => cap j-next j) (Finset.mem_univ i)]
      have other : (∑ j ∈ Finset.univ.erase i, (cap j-next j)) =
          ∑ j ∈ Finset.univ.erase i, (cap j-floor j) :=
        Finset.sum_congr rfl fun j hj => by simp [next,Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [other]
      simp only [next,Function.update_self]
      omega
    omega

/-- Every collection below capacity has a counterexample within any pool large enough.
The counterexample needs at most two more candidates than the total range. -/
theorem small_failure (e : Fin t → A → ℕ) (pool : Finset A) (cap : Fin t → ℕ)
    (hi : ∀ j a, a ∈ pool → e j a ≤ cap j) (short : 1+∑ j, cap j < pool.card) :
    ∃ s ⊆ pool, s.Nonempty ∧ s.card ≤ 2+(∑ j, cap j) ∧
      ∀ j x, x ∈ s → ∃ y ∈ s, y ≠ x ∧ e j y ≤ e j x := by
  classical
  obtain ⟨u,hu,size⟩ := Finset.exists_subset_card_eq (show 2+(∑ j, cap j) ≤ pool.card by omega)
  have fail : ¬ Covers e u := by
    intro ok
    have h := capacity e u (fun _ => 0) cap ok fun j a ha => ⟨Nat.zero_le _, hi j a (hu ha)⟩
    simp only [Nat.sub_zero,size] at h
    omega
  unfold Covers at fail
  push_neg at fail
  obtain ⟨s,hs,yes,bad⟩ := fail
  exact ⟨s,hs.trans hu,yes,(Finset.card_le_card hs).trans_eq size,bad⟩

/-- Setting j is a ramp over one consecutive block of possible witness ranks. -/
def ramp {N} (B : ℕ) (j : Fin t) (x : Fin N) := min B (x.val-j.val*B)

theorem ramps_cover {N t B : ℕ} (settings : 0<t) (enough : N ≤ 1+t*B) :
    Covers (ramp (t := t) (N := N) B) Finset.univ := by
  intro s _ yes
  obtain ⟨x,hx,low⟩ := s.exists_min_image Fin.val yes
  by_cases single : ∀ y ∈ s, y=x
  · exact ⟨⟨0,settings⟩,x,hx,fun y hy ne => (ne (single y hy)).elim⟩
  push_neg at single
  obtain ⟨z,hz,ne⟩ := single
  have below : x.val < z.val := lt_of_le_of_ne (low z hz) fun eq => ne (Fin.ext eq.symm)
  have inside : x.val < t*B := by have := z.isLt; omega
  have pos : 0<B := by by_contra! zero; simp [show B=0 by omega] at inside
  let j : Fin t := ⟨x.val / B,(Nat.div_lt_iff_lt_mul pos).mpr inside⟩
  refine ⟨j,x,hx,fun y hy different => ?_⟩
  have later : x.val < y.val := lt_of_le_of_ne (low y hy) fun eq => different (Fin.ext eq.symm)
  have split : j.val*B + x.val%B = x.val := by simpa [j,Nat.mul_comm] using Nat.div_add_mod x.val B
  have rem := Nat.mod_lt x.val pos
  unfold ramp
  omega

/-- Exact frontier for t positive settings with levels 0 through B, on arbitrary hidden relations. -/
theorem suite_exists_iff {N t B : ℕ} (settings : 0<t) :
    (∃ e : Fin t → Fin N → ℕ, (∀ i a, e i a ≤ B) ∧ Covers e Finset.univ) ↔ N ≤ 1+t*B := by
  constructor
  · rintro ⟨e,hi,ok⟩
    simpa using capacity e Finset.univ (fun _ => 0) (fun _ => B) ok
      (fun i a _ => ⟨Nat.zero_le _, hi i a⟩)
  · intro enough
    exact ⟨ramp B,fun _ _ => min_le_left ..,ramps_cover settings enough⟩

/-- A failing witness relation can itself have a short description in disjunctive normal form. -/
theorem small_DNF {s : ℕ} (e : Fin t → ParityQueries.Word s → ℕ) (cap : Fin t → ℕ)
    (hi : ∀ j a, e j a ≤ cap j) (short : 1 + ∑ j, cap j < 2^s) :
    ∃ xs : List (ParityQueries.Word s), xs.Nodup ∧ xs ≠ [] ∧ xs.length ≤ 2 + ∑ j, cap j ∧
      ∀ j x, ParityQueries.evalDNF (ParityQueries.pointDNF xs) x = true →
        ∃ y, ParityQueries.evalDNF (ParityQueries.pointDNF xs) y = true ∧ y ≠ x ∧ e j y ≤ e j x := by
  have count : (Finset.univ : Finset (ParityQueries.Word s)).card = 2^s := by
    simp [ParityQueries.Word, Transmission.Word, Fintype.card_fun]
  obtain ⟨w, _, yes, few, fail⟩ := small_failure e Finset.univ cap (fun j a _ => hi j a) (count ▸ short)
  refine ⟨w.toList, w.nodup_toList, ?_, by simpa using few, ?_⟩
  · intro empty
    obtain ⟨x,hx⟩ := yes
    have : x ∈ w.toList := by simpa using hx
    simp [empty] at this
  · simpa only [ParityQueries.pointDNF_matches, Finset.mem_toList] using fail

theorem sixteen_bits {t : ℕ} (settings : 0<t) :
    (∃ e : Fin t → Fin 65536 → ℕ, (∀ i a, e i a ≤ 255) ∧ Covers e Finset.univ) ↔ 257 ≤ t := by
  rw [suite_exists_iff settings]
  omega

/-- Continuous energies are measured relative to a guaranteed spectral gap per setting.
All energies can be shifted by a different baseline in each setting. -/
theorem physical_capacity (e : Fin t → A → ℝ) (pool : Finset A) (base width gap : Fin t → ℝ)
    (positive : ∀ j, 0<gap j) (inside : ∀ j x, x ∈ pool → base j ≤ e j x ∧ e j x ≤ base j+width j)
    (resolves : ∀ s ⊆ pool, s.Nonempty → ∃ j x, x ∈ s ∧ ∀ y ∈ s, y ≠ x → e j x+gap j ≤ e j y) :
    pool.card ≤ 1 + ∑ j, ⌊width j/gap j⌋₊ := by
  let bins j x := ⌊(e j x-base j)/gap j⌋₊
  have cap j x (hx : x ∈ pool) : bins j x ≤ ⌊width j/gap j⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_right (by have := (inside j x hx).2; linarith) (positive j).le)
  have cover : Covers bins pool := by
    intro s sub yes
    obtain ⟨j,x,hx,step⟩ := resolves s sub yes
    refine ⟨j,x,hx,fun y hy ne => ?_⟩
    have h := step y hy ne
    have nonneg := div_nonneg (sub_nonneg.mpr (inside j x (sub hx)).1) (positive j).le
    have shift : (e j x-base j)/gap j + 1 ≤ (e j y-base j)/gap j := by
      apply (le_div_iff₀ (positive j)).mpr
      rw [add_mul, div_mul_cancel₀ _ (positive j).ne', one_mul]
      linarith
    have count := Nat.floor_mono shift
    change ⌊(e j x-base j)/gap j⌋₊ + 1 ≤ _
    simpa only [← Nat.cast_one (R := ℝ), Nat.floor_add_natCast nonneg] using count
  simpa using capacity bins pool (fun _ => 0) (fun j => ⌊width j/gap j⌋₊) cover
    (fun i a ha => ⟨Nat.zero_le _,cap i a ha⟩)

end PhysicalPnp.SpectralIsolation
