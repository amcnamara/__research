import Std

namespace CenteredGroupExcess

def lift (a b : Nat) := (10 * a + 6 * b) % 15 - 1

theorem crt (a b : Nat) (ha : a < 3) (hb : b < 5)
    (nz : ¬(a = 0 ∧ b = 0)) :
    lift a b ≤ 13 ∧ (lift a b + 1) % 3 = a ∧ (lift a b + 1) % 5 = b := by
  unfold lift
  omega

theorem recover {I : Type} (a b : I → Nat)
    (ha : ∀ i, a i < 3) (hb : ∀ i, b i < 5) :
    (∀ i, ¬(a i = 0 ∧ b i = 0)) ↔
    (∃ d : I → Nat, ∀ i, d i ≤ 13 ∧ (d i + 1) % 3 = a i ∧ (d i + 1) % 5 = b i) := by
  constructor
  · intro clean
    exact ⟨fun i => lift (a i) (b i), fun i => crt _ _ (ha i) (hb i) (clean i)⟩
  · rintro ⟨d, hd⟩ i ⟨h1, h2⟩
    obtain ⟨h3,h4,h5⟩ := hd i
    omega

theorem flip (d : Nat) (h : d ≤ 13) :
    133 - (60 + d) = 60 + (13 - d) ∧
    ((13 - d + 1) + (d + 1)) % 15 = 0 := by omega

/-- Every simultaneous zero in the outer pair survives an arbitrary
    choice of inner words from the protected auxiliary spaces. -/
theorem blockObstruction {I J : Type} (a b : I → Nat) (u v : I → J → Nat)
    (hit : ∃ i, a i = 0 ∧ b i = 0)
    (inside : ∀ i, ∃ j, u i j = 0 ∧ v i j = 0) :
    ∃ i j, (a i + u i j) % 3 = 0 ∧ (b i + v i j) % 5 = 0 := by
  obtain ⟨i, ha, hb⟩ := hit
  obtain ⟨j, hu, hv⟩ := inside i
  exact ⟨i,j,by simp [ha,hb,hu,hv]⟩

theorem nearest (t z : Nat) (hz : 60 ≤ z ∧ z ≤ 73) :
    let c := min 73 (max 60 t)
    (t - z) + (z - t) = (t - c) + (c - t) + ((c - z) + (z - c)) := by
  dsimp
  omega

#print axioms crt
#print axioms recover
#print axioms flip
#print axioms blockObstruction
#print axioms nearest

end CenteredGroupExcess
