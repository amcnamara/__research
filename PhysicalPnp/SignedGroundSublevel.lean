import PhysicalPnp.SignedGroundPortCapacity

/-! An exact threshold representation of independent visible one-hot blocks
needs one pin per block in every frame. The legal energies may differ. -/

namespace PhysicalPnp.SignedGroundPortCapacity

open SignedGroundMedian (Covers energy)
open SignedCut (Network)

private theorem join_read : ∀ g a b : Bool,
    (g ^^ merge (!g) a b) = ((g ^^ a) || (g ^^ b)) := by decide

/-- Any threshold whose visible projections are precisely the choice words
requires distinct pin settings on the monochromatic subalphabet. -/
theorem sublevel [Fintype V] [Fintype E] (G : Network V E) (strength : E → ℝ)
    (field : V → Bool → ℝ) (pos : ∀ e, 0≤strength e) (pin : Fin k → V) (cover : Covers G pin)
    (port : Fin b → Fin q → V) (frame : Fin b → Fin q → Bool) (T : ℝ)
    (encode : ∀ w : Fin b → Fin q, ∃ s, energy G strength field s ≤ T ∧
      ∀ i j, read port frame s i j = decide (w i=j))
    (sound : ∀ s, energy G strength field s ≤ T → ∃ w : Fin b → Fin q,
      ∀ i j, read port frame s i j = decide (w i=j))
    (letter : Fin b → Fin h ↪ Fin q) (polarity : Fin b → Bool)
    (same : ∀ i j, frame i (letter i j) = polarity i) : h^b ≤ 2^k := by
  classical
  choose state cost view using encode
  let lift (u : Fin b → Fin h) := state (fun i => letter i (u i))
  let tag (u : Fin b → Fin h) (j : Fin k) := lift u (pin j)
  have inject : Function.Injective tag := by
    intro u v eq
    funext i
    by_contra diff
    let a := letter i (u i)
    let b' := letter i (v i)
    have distinct : a ≠ b' := fun h => diff ((letter i).injective h)
    let merged (t : Bool) := fun j => merge t (lift u j) (lift v j)
    have low (j : Fin q) : read port frame (merged (polarity i)) i j=false :=
      erase_pair distinct (frame i) (polarity i) (same i (u i)) (same i (v i)) j _ _ (view _ i j) (view _ i j)
    have high (j : Fin q) (matchPolarity : frame i j=polarity i) :
        read port frame (merged (!(polarity i))) i j = (decide (a=j) || decide (b'=j)) := by
      change (frame i j ^^ merge (!(polarity i)) _ _) = _
      rw [← matchPolarity,join_read]
      change (read port frame (lift u) i j || read port frame (lift v) i j) = _
      rw [view,view]
    have left : T < energy G strength field (merged (polarity i)) := by
      by_contra! good
      obtain ⟨w,ok⟩ := sound _ good
      have atPort := ok i (w i)
      simp [low] at atPort
    have right : T < energy G strength field (merged (!(polarity i))) := by
      by_contra! good
      obtain ⟨w,ok⟩ := sound _ good
      have first := (ok i a).symm.trans (high a (same i (u i)))
      have second := (ok i b').symm.trans (high b' (same i (v i)))
      exact distinct ((of_decide_eq_true (by simpa using first) : w i=a).symm.trans
        (of_decide_eq_true (by simpa using second) : w i=b'))
    have both := pair_energy G strength field pos pin cover (lift u) (lift v)
      (fun j => congrFun eq j) (polarity i)
    change energy G strength field (merged (polarity i)) + energy G strength field (merged (!(polarity i))) ≤ _ at both
    linarith only [both,left,right,cost (fun j => letter j (u j)),cost (fun j => letter j (v j))]
  simpa using Fintype.card_le_of_injective tag inject

theorem trit_sublevel [Fintype V] [Fintype E] (G : Network V E) (strength : E → ℝ)
    (field : V → Bool → ℝ) (pos : ∀ e, 0≤strength e) (pin : Fin k → V) (cover : Covers G pin)
    (port : Fin b → Fin 3 → V) (frame : Fin b → Fin 3 → Bool) (T : ℝ)
    (represent : ∀ w : Fin b → Fin 3, ∃ s, energy G strength field s ≤ T ∧
      ∀ i j, read port frame s i j = decide (w i=j))
    (sound : ∀ s, energy G strength field s ≤ T → ∃ w : Fin b → Fin 3,
      ∀ i j, read port frame s i j = decide (w i=j)) : b ≤ k := by
  obtain ⟨letter,polarity,same⟩ := like_polarities frame
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (sublevel G strength field pos pin cover port frame T represent sound letter polarity same)

end PhysicalPnp.SignedGroundPortCapacity
