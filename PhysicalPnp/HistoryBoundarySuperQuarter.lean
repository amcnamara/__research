import PhysicalPnp.HistoryBoundaryCodeFraction
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Exact widths for two and three robust logical states

Restrict a universal code to two or three states before counting the
ordered pairs that each port can distinguish. For three states each port
distinguishes at most two ordered pairs, and each of the six ordered pairs
needs at least one more distinguishing port than the error budget.
Disjoint blocks attain the bounds for both alphabet sizes.
-/

namespace PhysicalPnp.HistoryBoundarySuperQuarter

open HistoryBoundaryCodeCapacity (Cells)
open HistoryBoundaryCodeNoise (Distance Universal directed)

variable {S T : Type} {b e s q d : ℕ}

theorem restrict_distance (code : S → Cells b) (h : Distance code e s) (f : T ↪ S) :
    Distance (code ∘ f) e s :=
  fun i j ne => h (f i) (f j) (fun same => ne (f.injective same))

/-- The integer Plotkin bound on any k selected logical states. -/
theorem restricted_bound [Fintype S] (code : S → Cells b) (h : Universal code e s)
    (k : ℕ) (size : k ≤ Fintype.card S) :
    k*(k-1)*(e+s+1) ≤ b*(k^2/4) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa using size : Fintype.card (Fin k) ≤ Fintype.card S)
  have subset := restrict_distance code ((HistoryBoundaryCodeNoise.universal_iff code e s).mp h) f
  simpa using (HistoryBoundaryCodeFraction.total_lower _ subset).trans
    (HistoryBoundaryCodeFraction.total_upper _)

theorem needs_two [Fintype S] (code : S → Cells b) (h : Universal code e s)
    (two : 2 ≤ Fintype.card S) : 2*(e+s+1) ≤ b := by
  simpa using restricted_bound code h 2 two

theorem needs_three [Fintype S] (code : S → Cells b) (h : Universal code e s)
    (three : 3 ≤ Fintype.card S) : 3*(e+s+1) ≤ b := by
  have count := restricted_bound code h 3 three
  norm_num at count
  omega

theorem at_most_two [Fintype S] (code : S → Cells b) (h : Universal code e s)
    (short : b < 3*(e+s+1)) : Fintype.card S ≤ 2 := by
  by_contra! three
  exact (Nat.not_le.mpr short) (needs_three code h three)

private def address (room : q*d ≤ b) : Fin q × Fin d ↪ Fin b :=
  finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb room)

private def bank (room : q*d ≤ b) (i : Fin q) : Fin d ↪ Fin b where
  toFun j := address room (i, j)
  inj' _ _ same := congrArg Prod.snd ((address room).injective same)

/-- One disjoint block of d lit ports per logical state. Additional ports stay off. -/
def blocks (room : q*d ≤ b) (i : Fin q) : Cells b := Finset.univ.map (bank room i)

theorem block_difference (room : q*d ≤ b) (i j : Fin q) (ne : i ≠ j) :
    directed (blocks room i) (blocks room j) = d := by
  have dis : Disjoint (blocks room i) (blocks room j) := by
    apply Finset.disjoint_left.mpr
    intro p hi hj
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨v, _, same⟩ := Finset.mem_map.mp hj
    exact ne (congrArg Prod.fst ((address room).injective same.symm))
  rw [directed, dis.sdiff_eq_left]
  simp [blocks]

theorem blocks_distance (room : q*(e+s+1) ≤ b) : Distance (blocks room) e s := by
  intro i j ne
  rw [block_difference room i j ne]
  omega

abbrev Fits (q b e s : ℕ) := ∃ code : Fin q → Cells b, Universal code e s

theorem blocks_fit (room : q*(e+s+1) ≤ b) : Fits q b e s :=
  ⟨blocks room, (HistoryBoundaryCodeNoise.universal_iff _ _ _).mpr (blocks_distance room)⟩

theorem two_iff : Fits 2 b e s ↔ 2*(e+s+1) ≤ b :=
  ⟨fun ⟨code, h⟩ => needs_two code h (by simp), blocks_fit⟩

theorem three_iff : Fits 3 b e s ↔ 3*(e+s+1) ≤ b :=
  ⟨fun ⟨code, h⟩ => needs_three code h (by simp), blocks_fit⟩

theorem binary_window (two : 2*(e+s+1) ≤ b) (short : b < 3*(e+s+1)) :
    Fits q b e s ↔ q ≤ 2 := by
  constructor
  · rintro ⟨code, h⟩
    simpa using at_most_two code h short
  · intro fits
    exact blocks_fit ((Nat.mul_le_mul_right _ fits).trans two)

theorem unary_window (short : b < 2*(e+s+1)) : Fits q b e s ↔ q ≤ 1 := by
  constructor
  · rintro ⟨code, h⟩
    by_contra! two
    exact (Nat.not_le.mpr short) (needs_two code h (by simpa using two))
  · intro one
    refine ⟨fun _ => ∅, (HistoryBoundaryCodeNoise.universal_iff _ _ _).mpr ?_⟩
    intro i j ne
    have hi := i.isLt
    have hj := j.isLt
    exact (ne (Fin.ext (by omega))).elim

/-- At one-third of a width of at least six, the exact universal alphabet is binary. -/
theorem third_iff (r : ℕ) (large : 2 ≤ r) (split : e+s = r) :
    Fits q (3*r) e s ↔ q ≤ 2 := binary_window (by omega) (by omega)

theorem three_ports_one_error (split : e+s = 1) : Fits q 3 e s ↔ q ≤ 1 :=
  unary_window (by omega)

end PhysicalPnp.HistoryBoundarySuperQuarter
