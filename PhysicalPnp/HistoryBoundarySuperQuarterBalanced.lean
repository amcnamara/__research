import PhysicalPnp.HistoryBoundarySuperQuarter
import Mathlib.Logic.Equiv.Finset

/-!
# Optimal directed separation per port for a fixed alphabet

Use each balanced subset of the logical alphabet as a port. The port is
on exactly for the members of that subset. The construction attains the
integer per-port bound when distances are summed over all ordered pairs.
Repeated copies preserve this exact distance-to-width ratio.
-/

namespace PhysicalPnp.HistoryBoundarySuperQuarter

open HistoryBoundaryCodeCapacity (Cells)
open HistoryBoundaryCodeNoise (Distance Universal directed)
open HistoryBoundaryCodeFraction (total onCount)
open ClauseTriplePins (Position)
open scoped BigOperators

private def number (q r : ℕ) : Position q r ≃ Fin (q.choose r) :=
  Encodable.fintypeEquivFin.trans (finCongr (ClauseTriplePins.position_count q r))

private def row {q : ℕ} (r : ℕ) (i : Fin q) : Finset (Position q r) :=
  Finset.univ.filter (fun p => i ∈ p.val)

def subsetCode {q : ℕ} (r : ℕ) (i : Fin q) : Cells (q.choose r) :=
  (row r i).map (number q r).toEmbedding

private theorem difference_iff {q r : ℕ} (i j : Fin q) (p : Position q r) :
    p ∈ row r i \ row r j ↔ i ∈ p.val ∧ j ∉ p.val := by simp [row]

theorem subset_distance {q r : ℕ} (positive : 0 < r) (i j : Fin q) (different : i ≠ j) :
    directed (subsetCode r i) (subsetCode r j) = (q-2).choose (r-1) := by
  let pool := (Finset.univ.erase i).erase j
  have size : pool.card = q-2 := by
    have mem : j ∈ Finset.univ.erase i := by simp [different.symm]
    simp [pool, Finset.card_erase_of_mem mem, Finset.card_erase_of_mem]
    omega
  have changeNames : subsetCode r i \ subsetCode r j = (row r i \ row r j).map (number q r).toEmbedding := by
    ext p
    simp only [subsetCode, Finset.mem_sdiff, Finset.mem_map_equiv]
  rw [directed, changeNames, Finset.card_map, ← size, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun p _ => p.val.erase i) ?_ ?_ ?_
  · intro p hp
    obtain ⟨on, off⟩ := (difference_iff i j p).mp hp
    refine Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_erase_of_mem on, p.property]⟩
    intro k hk
    obtain ⟨other, hk⟩ := Finset.mem_erase.mp hk
    exact Finset.mem_erase.mpr ⟨fun eq => off (eq ▸ hk), Finset.mem_erase.mpr ⟨other, Finset.mem_univ _⟩⟩
  · intro p hp t ht eq
    apply Subtype.ext
    simpa only [Finset.insert_erase ((difference_iff i j p).mp hp).1,
      Finset.insert_erase ((difference_iff i j t).mp ht).1] using congrArg (insert i) eq
  · intro u hu
    obtain ⟨inside, count⟩ := Finset.mem_powersetCard.mp hu
    have noI : i ∉ u := fun occurs =>
      (Finset.mem_erase.mp (Finset.mem_erase.mp (inside occurs)).2).1 rfl
    have noJ : j ∉ u := fun occurs => (Finset.mem_erase.mp (inside occurs)).1 rfl
    let p : Position q r := ⟨insert i u, by rw [Finset.card_insert_of_not_mem noI, count]; omega⟩
    refine ⟨p, (difference_iff i j p).mpr ⟨Finset.mem_insert_self _ _, ?_⟩, ?_⟩
    · change j ∉ insert i u
      simp [different.symm, noJ]
    · exact Finset.erase_insert noI

theorem subset_onCount (q r : ℕ) (p : Fin (q.choose r)) :
    onCount (subsetCode (q := q) r) p = r := by
  have support : Finset.univ.filter (fun i => p ∈ subsetCode r i) = ((number q r).symm p).val := by
    ext i
    simp [subsetCode, Finset.mem_map_equiv, row]
  exact (congrArg Finset.card support).trans ((number q r).symm p).property

private theorem uniform_sum {q b : ℕ} (code : Fin q → Cells b) (d : ℕ)
    (pair : ∀ i j, i ≠ j → directed (code i) (code j) = d) : total code = q*(q-1)*d := by
  have one (i : Fin q) : (∑ j, directed (code i) (code j)) = (q-1)*d := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      show directed (code i) (code i) = 0 by simp [directed], add_zero]
    calc
      _ = ∑ _j ∈ Finset.univ.erase i, d :=
        Finset.sum_congr rfl (fun j hj => pair i j (Finset.ne_of_mem_erase hj).symm)
      _ = _ := by simp [Finset.card_erase_of_mem]
  simp [total, one, Nat.mul_assoc]

private theorem half_product (q : ℕ) : (q/2)*(q-q/2) = q^2/4 := by
  let a := q/2
  change a*(q-a) = q^2/4
  have cases : q=2*a ∨ q=2*a+1 := by dsimp [a]; omega
  rcases cases with even | odd
  · have rest : q-a=a := by omega
    have square : q^2 = 4*(a*a) := by rw [even]; ring
    rw [rest, square]
    omega
  · have rest : q-a=a+1 := by omega
    have square : q^2 = 4*(a*(a+1))+1 := by rw [odd]; ring
    rw [rest, square]
    omega

def width (q : ℕ) := q.choose (q/2)
def margin (q : ℕ) := (q-2).choose (q/2-1)

/-- The balanced-cut code attains the full ordered-pair counting bound. -/
theorem balanced_equality (q : ℕ) (two : 2 ≤ q) :
    q*(q-1)*margin q = width q * (q^2/4) := by
  have pos : 0 < q/2 := by omega
  calc
    _ = total (subsetCode (q := q) (q/2)) :=
      (uniform_sum _ _ (subset_distance pos)).symm
    _ = ∑ p, onCount (subsetCode (q := q) (q/2)) p * (q - onCount (subsetCode (q := q) (q/2)) p) := by
      simpa using HistoryBoundaryCodeFraction.total_eq (subsetCode (q := q) (q/2))
    _ = _ := by simp [subset_onCount, half_product, width]

/-- Duplicate every port m times on a numbered bank. -/
def repeatCode {S : Type} {b : ℕ} (code : S → Cells b) (m : ℕ) (i : S) : Cells (b*m) :=
  (code i ×ˢ (Finset.univ : Finset (Fin m))).map finProdFinEquiv.toEmbedding

theorem repeat_distance {S : Type} {b : ℕ} (code : S → Cells b) (m : ℕ) (i j : S) :
    directed (repeatCode code m i) (repeatCode code m j) = directed (code i) (code j) * m := by
  let copies := (Finset.univ : Finset (Fin m))
  have mapped : repeatCode code m i \ repeatCode code m j =
      ((code i ×ˢ copies) \ (code j ×ˢ copies)).map finProdFinEquiv.toEmbedding := by
    ext p
    simp only [repeatCode, copies, Finset.mem_sdiff, Finset.mem_map_equiv]
  have separate : (code i ×ˢ copies) \ (code j ×ˢ copies) = (code i \ code j) ×ˢ copies := by
    ext ⟨p,k⟩
    simp [copies]
  rw [directed, mapped, Finset.card_map, separate, Finset.card_product]
  simp [copies, directed]

def family (q m : ℕ) : Fin q → Cells (width q * m) := repeatCode (subsetCode (q/2)) m

theorem family_distance {q : ℕ} (two : 2 ≤ q) (m : ℕ) (i j : Fin q) (ne : i ≠ j) :
    directed (family q m i) (family q m j) = margin q * m := by
  rw [family, repeat_distance, subset_distance (by omega) i j ne]
  rfl

theorem margin_upper {q b e s : ℕ} (two : 2 ≤ q) (code : Fin q → Cells b) (h : Universal code e s) :
    e+s+1 ≤ b*(q^2/4) / (q*(q-1)) := by
  have positive : 0 < q*(q-1) := Nat.mul_pos (by omega) (by omega)
  apply (Nat.le_div_iff_mul_le positive).mpr
  simpa only [Nat.mul_comm (e+s+1) (q*(q-1))] using restricted_bound code h q (by simp)

/-- At every multiple of the balanced design width, exactly these integer budgets fit. -/
theorem multiple_iff {q : ℕ} (two : 2 ≤ q) (m e s : ℕ) :
    Fits q (width q * m) e s ↔ e+s < margin q * m := by
  constructor
  · rintro ⟨code, h⟩
    have positive : 0 < q*(q-1) := Nat.mul_pos (by omega) (by omega)
    apply Nat.le_of_mul_le_mul_left (c := q*(q-1)) _ positive
    calc
      _ ≤ width q*m*(q^2/4) := restricted_bound code h q (by simp)
      _ = (width q*(q^2/4))*m := by ring
      _ = (q*(q-1)*margin q)*m := by rw [balanced_equality q two]
      _ = _ := by ring
  · intro enough
    refine ⟨family q m, (HistoryBoundaryCodeNoise.universal_iff _ e s).mpr ?_⟩
    intro i j ne
    rwa [family_distance two m i j ne]

/-- One fixed code must tolerate the indicated fraction, for every split of its integer budget. -/
def Attains (q a c : ℕ) : Prop :=
  ∃ (b r : ℕ) (code : Fin q → Cells b), 0 < b ∧ a*b ≤ c*r ∧
    ∀ e s, e+s=r → Universal code e s

/-- For positive denominator c and q≥2 the attainable error fractions a/c form an open interval
at its upper end. The supremum is floor(q²/4)/(q·(q−1)). -/
theorem fraction_iff {q a c : ℕ} (two : 2 ≤ q) (den : 0 < c) :
    Attains q a c ↔ a*(q*(q-1)) < c*(q^2/4) := by
  let pairs := q*(q-1)
  let balance := q^2/4
  have pairPos : 0 < pairs := Nat.mul_pos (by omega) (by omega)
  have widthPos : 0 < width q := Nat.choose_pos (Nat.div_le_self _ _)
  change Attains q a c ↔ a*pairs < c*balance
  constructor
  · rintro ⟨b, r, code, _, tolerate, good⟩
    have count : pairs*(r+1) ≤ b*balance := by
      simpa [pairs, balance] using restricted_bound code (good r 0 (by simp)) q (by simp)
    apply Nat.lt_of_mul_lt_mul_left (a := b)
    calc
      b*(a*pairs) = pairs*(a*b) := by ring
      _ ≤ pairs*(c*r) := Nat.mul_le_mul_left _ tolerate
      _ < pairs*(c*(r+1)) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (by omega) den) pairPos
      _ = c*(pairs*(r+1)) := by ring
      _ ≤ c*(b*balance) := Nat.mul_le_mul_left _ count
      _ = b*(c*balance) := by ring
  · intro below
    have equality : pairs*margin q = width q*balance := balanced_equality q two
    have room : a*width q < c*margin q := by
      apply Nat.lt_of_mul_lt_mul_left (a := pairs)
      calc
        pairs*(a*width q) = (a*pairs)*width q := by ring
        _ < (c*balance)*width q := Nat.mul_lt_mul_of_pos_right below widthPos
        _ = c*(width q*balance) := by ring
        _ = c*(pairs*margin q) := by rw [equality]
        _ = pairs*(c*margin q) := by ring
    refine ⟨width q*c, a*width q, family q c, Nat.mul_pos widthPos den, ?_, ?_⟩
    · exact le_of_eq (by ring)
    · intro e s split
      apply (HistoryBoundaryCodeNoise.universal_iff _ e s).mpr
      intro i j ne
      rw [family_distance two c i j ne, split, Nat.mul_comm (margin q) c]
      exact room

end PhysicalPnp.HistoryBoundarySuperQuarter
