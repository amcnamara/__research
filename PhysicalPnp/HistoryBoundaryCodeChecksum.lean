import PhysicalPnp.HistoryBoundaryCodeCapacity
import Mathlib.Algebra.Group.Fin.Basic

/-! A constant-weight code obtained by summing port labels modulo the number
of ports. The enumeration and codeword lookup are executable. The physical
quantity bounded here is code width, without a bound on lookup time.

This is the distance-four construction of Graham and Sloane, *Lower Bounds
for Constant Weight Codes*, Theorem 1 (1980).
<https://doi.org/10.1109/TIT.1980.1056141> -/
namespace PhysicalPnp.HistoryBoundaryCodeChecksum

open HistoryBoundaryCodeCapacity (Cells capacity)

def checksum {b : ℕ} [NeZero b] (x : Cells b) : Fin b := ∑ i ∈ x, i

/-- A single exchanged coordinate changes the checksum: common port labels
cancel, and different ports are different residues modulo b. -/
theorem apart {b : ℕ} [NeZero b] (x y : Cells b) (weight : x.card=y.card)
    (color : checksum x=checksum y) (ne : x≠y) : 1 < (x \ y).card := by
  have present : (x \ y).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun empty =>
    ne (Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp empty) weight.ge)
  by_contra! nearby
  have one : (x \ y).card=1 := by have positive := present.card_pos; omega
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp one
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp ((Finset.card_sdiff_comm weight).symm.trans one)
  have diff : (∑ p ∈ x \ y, p) = ∑ p ∈ y \ x, p :=
    (Finset.sum_sdiff_eq_sum_sdiff_iff (f:=fun p : Fin b => p)).mpr color
  have same : i=j := by simpa [hi,hj] using diff
  have left : i∈x \ y := by simp [hi]
  have right : j∈y \ x := by simp [hj]
  exact (Finset.mem_sdiff.mp left).2 (same ▸ (Finset.mem_sdiff.mp right).1)

def bucket (b : ℕ) [NeZero b] (c : Fin b) : List (ClauseTriplePins.Position b (b/2)) :=
  (ClauseTriplePins.positions b (b/2)).filter (fun x => checksum x.val == c)

private theorem bucket_nodup (b : ℕ) [NeZero b] (c : Fin b) : (bucket b c).Nodup :=
  (ClauseTriplePins.positions_nodup b (b/2)).filter _

private theorem size (b : ℕ) [NeZero b] (c : Fin b) :
    (bucket b c).length =
      (Finset.univ.filter (fun x : ClauseTriplePins.Position b (b/2) => checksum x.val=c)).card := by
  rw [←List.toFinset_card_of_nodup (bucket_nodup b c)]
  congr 1
  ext x
  simp [bucket]

theorem partition (b : ℕ) [NeZero b] : (∑ c : Fin b, (bucket b c).length) = capacity b := by
  simp only [size]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp [ClauseTriplePins.position_count,capacity]

/-- This is the unrounded average lower bound, including a remainder in
the middle-layer count when it is divided by the number of checksums. -/
theorem above_average (b : ℕ) [NeZero b] :
    ∃ c : Fin b, capacity b ≤ b*(bucket b c).length := by
  obtain ⟨c,_,greatest⟩ := Finset.exists_max_image Finset.univ
    (fun c : Fin b => (bucket b c).length) Finset.univ_nonempty
  refine ⟨c,?_⟩
  calc
    capacity b = ∑ j : Fin b, (bucket b j).length := (partition b).symm
    _ ≤ ∑ _j : Fin b, (bucket b c).length := Finset.sum_le_sum greatest
    _ = _ := by simp

theorem large_bucket (q b : ℕ) [NeZero b] (fits : q*b≤capacity b) :
    ∃ c : Fin b, q≤(bucket b c).length := by
  obtain ⟨c,tall⟩ := above_average b
  exact ⟨c,Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_comm q b] using fits.trans tall) (NeZero.pos b)⟩

private def scan (q b : ℕ) [NeZero b] : Option (Fin b) :=
  (List.finRange b).find? (fun c => decide (q≤(bucket b c).length))

def chosen (q b : ℕ) [NeZero b] : Fin b := (scan q b).getD 0

theorem chosen_size (q b : ℕ) [NeZero b] (fits : q*b≤capacity b) :
    q≤(bucket b (chosen q b)).length := by
  obtain ⟨c,large⟩ := large_bucket q b fits
  have hit : (scan q b).isSome = true :=
    List.find?_isSome.mpr ⟨c,List.mem_finRange c,decide_eq_true large⟩
  cases found : scan q b with
  | none => simp [found] at hit
  | some c =>
    have h := List.find?_some (p:=fun c => decide (q≤(bucket b c).length)) found
    simpa only [chosen,found,Option.getD_some,decide_eq_true_eq] using h

private def slot {q b : ℕ} [NeZero b] (fits : q*b≤capacity b) (i : Fin q) :
    Fin (bucket b (chosen q b)).length := ⟨i.val,i.isLt.trans_le (chosen_size q b fits)⟩

/-- Find a checksum class with sufficient capacity, and take its first q
middle-layer supports in the public combination order. -/
def code {q b : ℕ} [NeZero b] (fits : q*b≤capacity b) (i : Fin q) : Cells b :=
  ((bucket b (chosen q b)).get (slot fits i)).val

theorem code_weight {q b : ℕ} [NeZero b] (fits : q*b≤capacity b) (i : Fin q) :
    (code fits i).card=b/2 := ((bucket b (chosen q b)).get (slot fits i)).property

theorem code_checksum {q b : ℕ} [NeZero b] (fits : q*b≤capacity b) (i : Fin q) :
    checksum (code fits i)=chosen q b := by
  have inside := (bucket b (chosen q b)).get_mem (slot fits i)
  exact beq_iff_eq.mp (List.mem_filter.mp inside).2

theorem code_injective {q b : ℕ} [NeZero b] (fits : q*b≤capacity b) : Function.Injective (code fits) := by
  intro i j h
  have idx := (bucket_nodup b (chosen q b)).get_inj_iff.mp (Subtype.ext h)
  exact Fin.ext (congrArg (fun k : Fin (bucket b (chosen q b)).length => k.val) idx)

theorem code_apart {q b : ℕ} [NeZero b] (fits : q*b≤capacity b) (i j : Fin q) (ne : i≠j) :
    1 < (code fits i \ code fits j).card :=
  apart _ _ ((code_weight fits i).trans (code_weight fits j).symm)
    ((code_checksum fits i).trans (code_checksum fits j).symm) (fun h => ne (code_injective fits h))

theorem exists_code (q b : ℕ) (positive : 0<b) (fits : q*b≤capacity b) :
    ∃ f : Fin q → Cells b, ∀ i j, i≠j → 1 < (f i \ f j).card := by
  letI : NeZero b := ⟨positive.ne'⟩
  exact ⟨code fits,code_apart fits⟩

theorem zero_ports (q : ℕ) :
    (∃ f : Fin q → Cells 0, ∀ i j, i≠j → 1 < (f i \ f j).card) ↔ q≤1 := by
  constructor
  · rintro ⟨f,gap⟩
    by_contra! many
    let i : Fin q := ⟨0,by omega⟩
    let j : Fin q := ⟨1,by omega⟩
    have far := gap i j (by intro same; simpa [i,j] using congrArg Fin.val same)
    have none : (f i \ f j).card≤0 := by simpa using Finset.card_le_univ (f i \ f j)
    omega
  · intro small
    refine ⟨fun _ => ∅,fun i j ne => False.elim (ne (Fin.ext ?_))⟩
    have := i.isLt
    have := j.isLt
    omega

theorem hundred_fits : (2^100)*111≤capacity 111 := by
  rw [capacity,Nat.choose_eq_fast_choose]
  decide

theorem hundred_bits : ∃ f : Fin (2^100) → Cells 111, ∀ i j, i≠j → 1 < (f i \ f j).card :=
  exists_code _ _ (by decide) hundred_fits

end PhysicalPnp.HistoryBoundaryCodeChecksum
