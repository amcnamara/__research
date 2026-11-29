import OppositeBankHistogram

/-! Finite price comparisons for a cyclic mark and the improved literal threshold. -/
namespace OppositeBankVerifier

set_option maxRecDepth 25000
set_option maxHeartbeats 4000000

/-- Integer form of (1 - c/16200)^11 ≤ (1 - 137/16200)^price,
with the precise equality columns on the attainable table. -/
theorem tilted_mark_prices : ∀ i j : Fin 16,
    let c := count i.val j.val
    let a := price c
    let l := (16200-c)^11 * 16200^a
    let r := 16063^a * 16200^11
    l ≤ r ∧ (l = r ↔ c = 0 ∨ c = 137) := by decide

theorem numbered_mark_pass_four_hundred (printer : FiveRow.Printer) (ss : Fin P → Star n)
    (x : Fin n → Bool) (address : Fin P → Fin 15 × Fin 15) (root : Bool)
    (approximation : 400*allComparisons ss x ≤ 90000*marks ss x address+225*P)
    (strict : 4400*marks ss x address < 1359*P) :
    let cs := source ss
    let w := FiveRow.optimalWord printer cs.get (betterWord ss x) root
    32*FiveRow.loss w (FiveRow.numbered printer cs.get) < 3*cs.length := by
  have h := (numbered_histogram printer ss x root).2.1
  have cert := histogram_certificate ss x
  dsimp only
  rw [h, source_length]
  omega

end OppositeBankVerifier

#print axioms OppositeBankVerifier.tilted_mark_prices
#print axioms OppositeBankVerifier.numbered_mark_pass_four_hundred
