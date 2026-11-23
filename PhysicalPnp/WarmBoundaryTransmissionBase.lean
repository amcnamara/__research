import PhysicalPnp.WarmScanCouplingPinned

/-! A graph-bond notion of separation and a pinned remote occupation for
the existing signed-graph Gibbs distribution at fugacity three quarters. -/
namespace PhysicalPnp.WarmBoundaryTransmission

open WarmIsingInfluence (Free neighborhood pinnedEnergy)
variable {V J : Type*} [DecidableEq V] [Fintype J]

/-- A walk of exactly k bonds starting at the supplied vertex and ending at s. -/
inductive Route (G : SignedCut.Network V J) (s : V) : ℕ→V→Prop
  | here : Route G s 0 s
  | bond {k : ℕ} {i j : V} (edge : j∈neighborhood G i) (rest : Route G s k j) : Route G s (k+1) i

def separated (G : SignedCut.Network V J) (s : V) (L : ℕ) (t : V) := ∀k,k<L→¬Route G s k t

theorem separated_succ (G : SignedCut.Network V J) (s t : V) (L : ℕ) :
    separated G s (L+1) t ↔ t≠s ∧ ∀j∈neighborhood G t,separated G s L j := by
  constructor
  · intro far
    exact ⟨fun e=>far 0 (by omega) (e ▸ Route.here),fun _ edge k small path=>far (k+1) (by omega) (.bond edge path)⟩
  · rintro ⟨distinct,next⟩ k small path
    cases path with
    | here => exact distinct rfl
    | bond edge rest => exact next _ edge _ (by omega) rest

/-- A unit-Lipschitz public height provides a separation certificate even
when no shortest-path table has been constructed. -/
theorem separated_of_height (G : SignedCut.Network V J) (s t : V) (L : ℕ) (h : V→ℕ)
    (origin : h s=0) (unit : ∀i,∀j∈neighborhood G i,h i≤h j+1) (large : L≤h t) :
    separated G s L t := by
  have along {k : ℕ} {v : V} (path : Route G s k v) : h v≤k := by
    induction path with
    | here => omega
    | bond edge rest ih => exact (unit _ _ edge).trans (Nat.succ_le_succ ih)
  exact fun k small path=>by have := along path; omega

def readSite (s t : V) (distinct : s≠t) : Free {s} := ⟨t,by simpa using distinct.symm⟩

/-- Probability of observing true at t with the sole fixed site s set to b. -/
noncomputable def occ [Fintype V] (G : SignedCut.Network V J) (s t : V) (distinct : s≠t) (b : Bool) : ℝ :=
  GibbsPatterns.probability (pinnedEnergy G {s} (fun _=>b)) (3/4:ℝ) (fun x=>x (readSite s t distinct)=true)

end PhysicalPnp.WarmBoundaryTransmission
