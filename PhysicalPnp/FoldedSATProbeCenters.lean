import PhysicalPnp.FoldedSATProbeSignal
import PhysicalPnp.UniqueProbeTranscriptCore

/-! A center query detects its Boolean assignment with a two-unit
threshold margin. The enumeration works even with arbitrary coordinatewise
output perturbations of size one. -/

namespace PhysicalPnp.FoldedSAT.Probe

open RobustWitness (Formula)
open RobustRibbon (Interval)
open CubeFaceZero
open UniqueProbeTranscript (Tree)

noncomputable section

private def mid : Interval := ⟨1/2, by norm_num⟩

def point (s : Fin n → Bool) : Cube 3 :=
  ⟨![(pack n s mid).val,1/2,1/2],by
    constructor <;> intro i <;> fin_cases i
    · exact (pack n s mid).2.1
    · norm_num
    · norm_num
    · exact (pack n s mid).2.2
    · norm_num
    · norm_num⟩

theorem value (F : Formula n) (s : Fin n → Bool) :
    device F (point s) 0 = if F.eval s then 0 else 4 := by
  change signal F (pack n s mid).val = _
  obtain ⟨bits,tip⟩ := itinerary s mid
  simp only [signal,base,bits,tip,RobustWitness.score_corner]
  cases F.eval s <;> norm_num [mid]

def hit (v : Fin 3 → ℝ) : Bool := decide (v 0 < 2)

theorem read_point (F : Formula n) (g : Cube 3 → Fin 3 → ℝ) (near : Within 1 g (device F))
    (s : Fin n → Bool) : hit (g (point s)) = F.eval s := by
  have err := abs_le.mp (near (point s) 0)
  rw [value] at err
  cases yes : F.eval s <;> simp only [yes,Bool.false_eq_true,↓reduceIte] at err
  · exact decide_eq_false (by linarith [err.1])
  · exact decide_eq_true (by linarith [err.2])

def scan : List (Fin n → Bool) → Tree (Cube 3) (Fin 3 → ℝ)
  | [] => .leaf false
  | s::rest => .ask (point s) (fun v => if hit v then .leaf true else scan rest)

private theorem scanned (F : Formula n) (g : Cube 3 → Fin 3 → ℝ) (near : Within 1 g (device F))
    (ss : List (Fin n → Bool)) : (scan ss).run g = ss.any F.eval := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [scan,UniqueProbeTranscript.Tree.run,read_point F g near,List.any_cons]
    cases F.eval s <;> simp [UniqueProbeTranscript.Tree.run,ih]

private theorem cost_up (ss : List (Fin n → Bool)) (g : Cube 3 → Fin 3 → ℝ) :
    (scan ss).cost g ≤ ss.length := by
  induction ss with
  | nil => exact le_rfl
  | cons s ss ih =>
    unfold UniqueProbeTranscript.Tree.cost at *
    simp only [scan,UniqueProbeTranscript.Tree.trace,List.length_cons]
    cases hit (g (point s)) <;> simp [UniqueProbeTranscript.Tree.trace,ih]

def reader (n : ℕ) : Tree (Cube 3) (Fin 3 → ℝ) := scan (Finset.univ : Finset (Fin n → Bool)).toList

theorem reader_correct (F : Formula n) (g : Cube 3 → Fin 3 → ℝ) (near : Within 1 g (device F)) :
    (reader n).run g = true ↔ ∃ s, F.eval s = true := by
  rw [reader,scanned F g near,List.any_eq_true]
  simp

theorem reader_cost (n : ℕ) (g : Cube 3 → Fin 3 → ℝ) : (reader n).cost g ≤ 2^n := by
  simpa [reader] using cost_up (Finset.univ : Finset (Fin n → Bool)).toList g

end
end PhysicalPnp.FoldedSAT.Probe
