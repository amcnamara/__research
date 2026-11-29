import ShortParityMoments

/-! Transfer of a nine-tenths ternary boundary to the full finite moment degree. -/
namespace ShortParity

variable {r n d : Nat} {X : System r n}

def NineTenthsThrough (X : System r n) (H : Nat) : Prop :=
  ∀ F, F ≠ emptyMask → weight F ≤ H → 9*weight F < 10*weight (boundary X F)

/-- The moment definition still uses cap 4d, which may exceed the tested radius H. -/
theorem nine_tenths_criterion (tern : ∀ j, weight (X.row j) = 3) (hd : 0 < d)
    (H : Nat) (radius : 580*d ≤ 171*H) (grow : NineTenthsThrough X H) : Criterion X d := by
  have small {F : Mask r} (lo : weight (boundary X F) ≤ 2*d) (size : 9*weight F ≤ 40*d) :
      9*weight F ≤ 10*weight (boundary X F) := by
    by_cases empty : F = emptyMask
    · simp [empty]
    · by_cases short : weight F ≤ H
      · exact Nat.le_of_lt (grow F empty short)
      · obtain ⟨G, gs, gb⟩ := trim_rows tern F H (2*d) (by omega) (by omega) lo
        have nonempty : G ≠ emptyMask := by
          intro e; rw [e, weight_empty] at gs; omega
        have := grow G nonempty (by omega)
        omega
  apply criterion_of_sizes ((20*d)/9)
  · intro S F lo hf
    have b := small (F := F) (by simpa [hf.2] using lo) (by have := hf.1; omega)
    rw [hf.2] at b; omega
  · intro F size lo
    have := small (F := F) lo (by omega)
    omega

theorem nine_tenths_horizon (tern : ∀ j, weight (X.row j) = 3) (H : Nat) (enough : 4 ≤ H)
    (grow : NineTenthsThrough X H) {K : Type u} [Zero K] [Add K] [Mul K] [LE K]
    (L : ScalarLaws K) (hz : (0:K) ≤ 0) (ha : ∀ x y : K, 0 ≤ x → 0 ≤ y → 0 ≤ x+y)
    (hs : ∀ x : K, 0 ≤ x*x) : FeasibleOver X ((171*H)/580) L := by
  apply finite_moments _ L hz ha hs
  exact nine_tenths_criterion tern (by omega) H (by omega) grow

#print axioms nine_tenths_criterion
#print axioms nine_tenths_horizon

end ShortParity
