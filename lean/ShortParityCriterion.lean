import ShortParityBoundary

/-! The three facts about short representatives used by the moment proofs. -/
namespace ShortParity

structure Criterion (X : System r n) (d : Nat) : Prop where
  unique : ∀ {S F G}, weight S ≤ 2*d → Rep X d S F → Rep X d S G → F = G
  join : ∀ {A B F G}, weight A ≤ 2*d → weight B ≤ 2*d → weight (sx A B) ≤ 2*d →
    Rep X d A F → Rep X d B G → Rep X d (sx A B) (sx F G)
  flip : ∀ {S F} (j : Fin r), 0 < d → weight S ≤ 2*d → weight (sx S (X.row j)) ≤ 2*d →
    Rep X d S F → Rep X d (sx S (X.row j)) (sx F (unitMask j))

variable {r n d : Nat} {X : System r n}

/-- A witness size bound and a growth test on differences imply all three facts. -/
theorem criterion_of_sizes (R : Nat)
    (small : ∀ {S F}, weight S ≤ 2*d → Rep X d S F → weight F ≤ R)
    (grow : ∀ H, weight H ≤ max (2*R) (R+1) → weight (boundary X H) ≤ 2*d →
      weight H ≤ 2*weight (boundary X H)) : Criterion X d := by
  have two := Nat.le_max_left (2*R) (R+1)
  have one := Nat.le_max_right (2*R) (R+1)
  constructor
  · intro S F G bound hf hg
    have := small bound hf
    have := small bound hg
    have := weight_sx F G
    have hb : boundary X (sx F G) = emptyMask := by rw [boundary_sx, hf.2, hg.2, sx_self]
    have hc := grow (sx F G) (by omega) (by simp [hb])
    rw [hb, weight_empty] at hc
    exact eq_of_sx_empty (empty_of_weight_zero (by omega))
  · intro A B F G ha hb hab hf hg
    have := small ha hf
    have := small hb hg
    have := weight_sx F G
    have eq : boundary X (sx F G) = sx A B := by rw [boundary_sx, hf.2, hg.2]
    have hc := grow (sx F G) (by omega) (by simpa [eq] using hab)
    rw [eq] at hc
    exact ⟨by omega, eq⟩
  · intro S F j _ lo hi hf
    have := small lo hf
    have sz := weight_sx F (unitMask j)
    rw [weight_unit] at sz
    have eq : boundary X (sx F (unitMask j)) = sx S (X.row j) := by
      rw [boundary_sx, hf.2, boundary_unit]
    have hc := grow (sx F (unitMask j)) (by omega) (by simpa [eq] using hi)
    rw [eq] at hc
    exact ⟨by omega, eq⟩

theorem Expansion.criterion (h : Expansion X d) : Criterion X d := by
  by_cases hd : 0 < d
  · apply criterion_of_sizes (4*d) (fun _ hf => hf.1)
    intro H size _
    exact h H (by omega)
  · have dz : d = 0 := by omega
    subst d
    constructor
    · intro _ _ _ _ hf hg
      exact rep_unique h hf hg
    · intro _ _ F G _ _ _ hf hg
      have ef : F = emptyMask := empty_of_weight_zero (by have := hf.1; omega)
      have eg : G = emptyMask := empty_of_weight_zero (by have := hg.1; omega)
      exact ⟨by simp [ef, eg], by rw [boundary_sx, hf.2, hg.2]⟩
    · intro _ _ _ bad; omega

instance : Coe (Expansion X d) (Criterion X d) := ⟨Expansion.criterion⟩

theorem Criterion.value (h : Criterion X d) {S F} (lim : weight S ≤ 2*d) (hf : Rep X d S F) :
    moment X d S = spin (dot F X.charge) := by
  classical
  have yes : HasRep X d S := ⟨F, hf⟩
  simp only [moment, dif_pos yes]
  rw [h.unique lim (Classical.choose_spec yes) hf]

theorem Criterion.toggle_value (h : Criterion X d) (hd : 0 < d) (j : Fin r)
    {S} (lo : weight S ≤ 2*d) (hi : weight (sx S (X.row j)) ≤ 2*d) :
    moment X d (sx S (X.row j)) = moment X d S * spin (X.charge j) := by
  by_cases hm : HasRep X d S
  · obtain ⟨F, hf⟩ := hm
    rw [h.value hi (h.flip j hd lo hi hf), h.value lo hf, dot_sx, dot_unit, spin_xor]
  · have hn : ¬HasRep X d (sx S (X.row j)) := by
      rintro ⟨G, hg⟩
      have hr := h.flip j hd hi (by simpa using lo) hg
      exact hm ⟨_, by simpa using hr⟩
    simp [moment_missing hm, moment_missing hn]

end ShortParity
