import PhysicalPnp.SignedCutMultiflow
import PhysicalPnp.SignedCut

/-!
Give each unit demand its own two terminals, attached to the old endpoints
by unit supply edges. Conservation fixes every current on a pendant edge.
Consequently this operation preserves unrestricted fractional routings on the
original supply graph, with one additional unit of load on each private edge.
-/

namespace PhysicalPnp.SignedCutTerminals

open SignedCutMultiflow (Network Flow divergence delta)

abbrev Site (V D : Type*) := V ⊕ (D ⊕ D)
abbrev Supply (E D : Type*) := E ⊕ (D ⊕ D)

def split (G : Network V E D) : Network (Site V D) (Supply E D) D where
  tail
    | .inl e => .inl (G.tail e)
    | .inr (.inl i) => .inr (.inl i)
    | .inr (.inr i) => .inl (G.sink i)
  head
    | .inl e => .inl (G.head e)
    | .inr (.inl i) => .inl (G.source i)
    | .inr (.inr i) => .inr (.inr i)
  source i := .inr (.inl i)
  sink i := .inr (.inr i)

section Flow

variable [Fintype E] [Fintype D] [DecidableEq V] [DecidableEq D] {G : Network V E D}

private theorem source_div (f : Supply E D → ℝ) (i : D) :
    divergence (split G) f (.inr (.inl i)) = f (.inr (.inl i)) := by
  simp [divergence, split, delta, Fintype.sum_sum_type, ite_mul]

private theorem sink_div (f : Supply E D → ℝ) (i : D) :
    divergence (split G) f (.inr (.inr i)) = -f (.inr (.inr i)) := by
  simp [divergence, split, delta, Fintype.sum_sum_type, ite_mul, Finset.sum_neg_distrib]

private theorem original_div (f : Supply E D → ℝ) (v : V) :
    divergence (split G) f (.inl v) = divergence G (fun e => f (.inl e)) v -
      (∑ i, delta v (G.source i) * f (.inr (.inl i))) +
      (∑ i, delta v (G.sink i) * f (.inr (.inr i))) := by
  simp only [divergence, split, Fintype.sum_sum_type, delta, Sum.inl.injEq, reduceCtorEq,
    if_false, zero_sub, sub_zero, neg_mul, Finset.sum_neg_distrib]
  ring

theorem source_current (F : Flow (split G)) (d i : D) :
    F.value d (.inr (.inl i)) = delta i d := by
  have h := F.balance d (.inr (.inl i))
  rw [source_div] at h
  simpa [split, delta] using h

theorem sink_current (F : Flow (split G)) (d i : D) :
    F.value d (.inr (.inr i)) = delta i d := by
  have h := F.balance d (.inr (.inr i))
  rw [sink_div] at h
  simpa [split, delta] using h

def project (F : Flow (split G)) : Flow G where
  value d e := F.value d (.inl e)
  balance d v := by
    have raw := F.balance d (.inl v)
    rw [original_div] at raw
    simp_rw [source_current, sink_current] at raw
    simp [split, delta, mul_ite] at raw
    unfold delta
    linarith

noncomputable def lift (F : Flow G) : Flow (split G) where
  value d
    | .inl e => F.value d e
    | .inr (.inl i) => delta i d
    | .inr (.inr i) => delta i d
  balance d v := by
    rcases v with v | (i | i)
    · rw [original_div, F.balance]
      simp [split, delta, mul_ite]
    · rw [source_div]
      simp [split, delta]
    · rw [sink_div]
      simp [split, delta]

theorem project_load (F : Flow (split G)) (e : E) : (project F).load e = F.load (.inl e) := rfl

theorem lift_load (F : Flow G) (e : E) : (lift F).load (.inl e) = F.load e := rfl

theorem terminal_load (F : Flow (split G)) (p : D ⊕ D) : F.load (.inr p) = 1 := by
  have nonneg (i d : D) : 0 ≤ delta i d := by unfold delta; split <;> norm_num
  cases p with
  | inl i => simp only [Flow.load, source_current, abs_of_nonneg (nonneg _ _)]; simp [delta]
  | inr i => simp only [Flow.load, sink_current, abs_of_nonneg (nonneg _ _)]; simp [delta]

/-- For a nonempty demand set, adding private terminals changes the optimal
uniform congestion to the larger of its former value and one. -/
theorem routable_iff [Nonempty D] (C : ℝ) :
    (∃ F : Flow (split G), ∀ e, F.load e ≤ C) ↔
      (∃ F : Flow G, ∀ e, F.load e ≤ C) ∧ 1 ≤ C := by
  constructor
  · rintro ⟨F, fits⟩
    obtain ⟨d⟩ := ‹Nonempty D›
    exact ⟨⟨project F, fun e => fits (.inl e)⟩,
      (terminal_load F (.inl d)).symm.trans_le (fits _)⟩
  · rintro ⟨⟨F, fits⟩, unit⟩
    refine ⟨lift F, fun e => ?_⟩
    rcases e with e | p
    · exact fits e
    · simpa only [terminal_load] using unit

end Flow

section Spins

open IsingSignedPatch (edgeCost)

/-- Supply edges prefer equal spins and demands prefer opposite spins. -/
def bonds (G : Network V E D) : SignedCut.Network V (E ⊕ D) where
  left := Sum.elim G.tail G.source
  right := Sum.elim G.head G.sink
  negative := Sum.elim (fun _ => false) (fun _ => true)

def copySpins (G : Network V E D) (x : V → Bool) : Site V D → Bool
  | .inl v => x v
  | .inr (.inl d) => x (G.source d)
  | .inr (.inr d) => x (G.sink d)

def pathCost (a b s t : Bool) :=
  edgeCost false s a + edgeCost false b t + edgeCost true s t

/-- Moving the two private spins can add exactly two units to the old demand
penalty. Copying both original endpoints always attains the old value. -/
theorem path_cost : ∀ a b s t, pathCost a b s t = edgeCost true a b ∨
    pathCost a b s t = edgeCost true a b + 2 := by decide

theorem path_copy : ∀ a b, pathCost a b a b = edgeCost true a b := by decide

theorem energy_eq [Fintype E] [Fintype D] (G : Network V E D) (x : V → Bool) :
    SignedCut.energy (bonds G) x = (∑ e, edgeCost false (x (G.tail e)) (x (G.head e))) +
      ∑ d, edgeCost true (x (G.source d)) (x (G.sink d)) := by
  simp [SignedCut.energy, Fintype.sum_sum_type, SignedCut.cost, bonds]

theorem split_energy [Fintype E] [Fintype D] (G : Network V E D) (x : Site V D → Bool) :
    SignedCut.energy (bonds (split G)) x =
      (∑ e, edgeCost false (x (.inl (G.tail e))) (x (.inl (G.head e)))) +
      ∑ d, pathCost (x (.inl (G.source d))) (x (.inl (G.sink d)))
        (x (.inr (.inl d))) (x (.inr (.inr d))) := by
  simp only [energy_eq, Fintype.sum_sum_type, split, pathCost, Finset.sum_add_distrib]
  omega

theorem project_energy [Fintype E] [Fintype D] (G : Network V E D) (x : Site V D → Bool) :
    SignedCut.energy (bonds G) (x ∘ Sum.inl) ≤ SignedCut.energy (bonds (split G)) x := by
  rw [energy_eq, split_energy]
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro d _
  rcases path_cost (x (.inl (G.source d))) (x (.inl (G.sink d)))
    (x (.inr (.inl d))) (x (.inr (.inr d))) with h | h <;> simp [h]

theorem copy_energy [Fintype E] [Fintype D] (G : Network V E D) (x : V → Bool) :
    SignedCut.energy (bonds (split G)) (copySpins G x) = SignedCut.energy (bonds G) x := by
  rw [split_energy, energy_eq]
  simp only [copySpins, path_copy]

theorem ground_bound_iff [Fintype E] [Fintype D] (G : Network V E D) (k : ℕ) :
    (∀ x, k ≤ SignedCut.energy (bonds (split G)) x) ↔
      ∀ x, k ≤ SignedCut.energy (bonds G) x := by
  constructor
  · intro h x
    simpa only [copy_energy] using h (copySpins G x)
  · intro h x
    exact (h _).trans (project_energy G x)

theorem flat_energy [Fintype E] [Fintype D] (G : Network V E D) :
    SignedCut.energy (bonds G) (fun _ => false) = Fintype.card D := by
  simp [energy_eq, edgeCost, HotChain.mismatch]

theorem flat_cost (G : Network V E D) (e : E ⊕ D) :
    SignedCut.cost (bonds G) (fun _ => false) e =
      Sum.elim (fun _ => 0) (fun _ => 1) e := by
  cases e <;> rfl

abbrev Broken (G : Network V E D) :=
  {e : Supply E D ⊕ D // SignedCut.cost (bonds (split G)) (fun _ => false) e ≠ 0}

def port (H : SignedCut.Network V E) (e : E) (side : Bool) :=
  if side then H.right e else H.left e

theorem matching (G : Network V E D) :
    Function.Injective (fun p : Broken G × Bool => port (bonds (split G)) p.1.val p.2) := by
  rintro ⟨⟨e, he⟩, s⟩ ⟨⟨f, hf⟩, t⟩ eq
  rcases e with e | d
  · exact (he rfl).elim
  rcases f with f | i
  · exact (hf rfl).elim
  cases s <;> cases t <;> simp_all [port, bonds, split]

end Spins

end PhysicalPnp.SignedCutTerminals
