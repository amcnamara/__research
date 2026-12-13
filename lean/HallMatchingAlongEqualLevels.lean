import HallCliqueConnectedFamilies

/-!
A matching whose edges are absent at possibly different vertices of a
flat comparability component rules out a larger selected clique there.
-/
open HallCliqueConnectedFamilies

namespace HallMatchingAlongEqualLevels
variable {G W R C : Type}

theorem covered (edges : List (R × C)) (rows : R → Bool) (cols : C → Bool)
    (cover : ∀ e ∈ edges, rows e.1 = true → cols e.2 = true → False) :
    (edges.map Prod.fst).countP rows + (edges.map Prod.snd).countP cols ≤ edges.length := by
  induction edges with
  | nil => simp
  | cons e es ih =>
    have h := ih (fun t ht => cover t (List.mem_cons_of_mem e ht))
    simp only [List.countP_map] at h
    have miss := cover e (List.mem_cons_self ..)
    cases a : rows e.1 <;> cases b : cols e.2 <;>
      simp [List.countP_cons,a,b] at miss ⊢ <;> omega

/-- When the list pairs each original row and column exactly once, large
    says that the original word selects more than one name per pair on
    average. There need be no input missing the entire matching. -/
theorem impossible [DecidableEq W] (S : G → Prop) (below : G → G → Prop)
    (y : G → R → C → Prop) (edges : List (R × C)) (start : G)
    (pick : G → W) (row : W → R → Bool) (col : W → C → Bool)
    (level : G → Nat) (k : Nat) (flat : ∀ x, S x → level x = k)
    (step : ∀ x z, below x z → level x + change (pick x) (pick z) ≤ level z)
    (legal : ∀ x, S x → ∀ i j, row (pick x) i = true → col (pick x) j = true → y x i j)
    (large : edges.length < (edges.map Prod.fst).countP (row (pick start))
      + (edges.map Prod.snd).countP (col (pick start)))
    (missing : ∀ e ∈ edges, ∃ x, S x ∧ Walk S below start x ∧ ¬ y x e.1 e.2) : False := by
  apply Nat.not_lt_of_ge _ large
  apply covered
  intro e he r c
  obtain ⟨x, hx, path, absent⟩ := missing e he
  have same := constant_on_walk pick level k flat step path
  rw [same] at r c
  exact absent (legal x hx _ _ r c)

#print axioms covered
#print axioms impossible
end HallMatchingAlongEqualLevels
