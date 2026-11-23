import PhysicalPnp.GibbsHeatCoins
import PhysicalPnp.IsingPatchDefects

/-! Transient first arrivals on the two-track verifier under a fixed,
single-spin, fugacity-one-half heat bath. The initial sweep visits the
disjoint interior crosses and leaves the selector's boundary votes untouched. -/
namespace PhysicalPnp.VerifierScheduledDefects

open LocalReferenceSpin (Formula)
open IsingTwoTrackVerifier (order energy State source)
open IsingImprovement (reference)
open IsingPatchLayout (Spin Side)
open IsingPatchDefects (Count block)
open IsingImprovementRadius (boundary originalPatch selectorVertex)

noncomputable section

def sites (N : ℕ) (i : Fin (Count N)) := Finset.univ.map (block N i)
def wanted (N : ℕ) (i : Fin (Count N)) (v : Spin N) := decide (v=block N i 0)
abbrev Better (F : Formula d) (x : State F) := energy F x<energy F (reference F)
def heat (F : Formula d) := GibbsHeatCoins.patch (IsingListPatch.cableSign (source F))

theorem site_card (N : ℕ) (i : Fin (Count N)) : (sites N i).card=5 := by simp [sites]

theorem separate (N : ℕ) (i j : Fin (Count N)) (ne : i≠j) : Disjoint (sites N i) (sites N j) := by
  rw [Finset.disjoint_left]
  intro v a b
  obtain ⟨r,_,rfl⟩ := Finset.mem_map.mp a
  obtain ⟨s,_,eq⟩ := Finset.mem_map.mp b
  exact ne (congrArg Prod.fst ((IsingPatchDefects.disjoint N) (a₁:=(i,r)) (a₂:=(j,s)) eq.symm))

theorem forbids (F : Formula d) :
    GibbsLastUpdate.Forbids (Better F) (sites (order F)) (wanted (order F)) Finset.univ := by
  intro x improves i _ pattern
  apply IsingPatchDefects.not_improving F x i _ improves
  intro j
  have h := pattern (block (order F) i j) (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  simpa [wanted,IsingPatchDefects.pattern] using h

def guard (F : Formula d) := Finset.univ.image (fun p : Bool × Side (order F) =>
  boundary (originalPatch F (selectorVertex F p.1)) p.2)

theorem necessary (F : Formula d) (x : State F) (same : ∀ i∈guard F,x i=reference F i) : ¬Better F x := by
  intro better
  let m := SignedCut.flip (reference F) x
  have improved : IsingImprovement.weight F m<0 :=
    (IsingImprovement.cut_improves F m).mpr (by simpa [m,SignedCut.flip_between] using better)
  obtain ⟨b,enough⟩ := IsingImprovementRadius.selector_boundary F m improved
  have absent (r : Side (order F)) : m (boundary (originalPatch F (selectorVertex F b)) r)=false := by
    have mem : boundary (originalPatch F (selectorVertex F b)) r∈guard F :=
      Finset.mem_image.mpr ⟨(b,r),Finset.mem_univ _,rfl⟩
    simp [m,SignedCut.flip,same _ mem]
  simp [IsingImprovementRadius.onBoundary,absent] at enough

/-- Print every cross site in tile order before the rest of the schedule. -/
def sweep (N : ℕ) : List (Spin N) := List.ofFn fun h : Fin (Count N*5) =>
  let p : Fin (Count N) × Fin 5 := finProdFinEquiv.symm h
  block N p.1 p.2

theorem sweep_mem (N : ℕ) (v : Spin N) : v∈sweep N ↔ ∃ i j,v=block N i j := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := List.mem_ofFn.mp h
    exact ⟨_,_,hp.symm⟩
  · rintro ⟨i,j,rfl⟩
    exact List.mem_ofFn.mpr ⟨finProdFinEquiv (i,j),by simp⟩

theorem sweep_nodup (N : ℕ) : (sweep N).Nodup := by
  rw [sweep,List.nodup_ofFn]
  exact (IsingPatchDefects.disjoint N).comp finProdFinEquiv.symm.injective

theorem sweep_length (N : ℕ) : (sweep N).length=5*Count N := by simp [sweep,Nat.mul_comm]

theorem sweep_away (F : Formula d) : ∀ v∈sweep (order F),v∉guard F := by
  intro v member intersection
  obtain ⟨i,j,rfl⟩ := (sweep_mem _ _).mp member
  obtain ⟨⟨s,r⟩,_,eq⟩ := Finset.mem_image.mp intersection
  exact IsingPatchDefects.block_ne_boundary _ i j _ r eq.symm

theorem sweep_covers (N : ℕ) (i : Fin (Count N)) : sites N i⊆(sweep N).toFinset := by
  intro v mem
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp mem
  exact List.mem_toFinset.mpr ((sweep_mem N _).mpr ⟨i,j,rfl⟩)

/-- At any endpoint after a complete cross update the bound holds uniformly,
including a start already in the target. -/
theorem endpoint (F : Formula d) (schedule : List (Spin (order F)))
    (complete : ∀ i,sites (order F) i⊆schedule.toFinset) (start : State F) :
    GibbsLastUpdate.run (heat F) schedule (GibbsBarrier.mark (Better F)) start ≤
      (1-(1/17:ℝ)^5)^Count (order F) := by
  have h := GibbsLastUpdate.covered (heat F) (η:=1/17) (by norm_num) (by norm_num)
    (GibbsHeatCoins.patch_minor _) _ _ Finset.univ (fun i _ j _ => separate _ i j) _ (forbids F) schedule
    (fun i _ => complete i) start
  simpa only [site_card,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h

/-- All intermediate times are counted. The tail is any prespecified list of
single-site heat-bath updates and may include arbitrarily many full sweeps. -/
theorem first_hit (F : Formula d) (tail : List (Spin (order F))) :
    GibbsLastUpdate.ever (heat F) (Better F) (sweep (order F)++tail) (reference F) ≤
      (tail.length+1 : ℝ)*(1-(1/17:ℝ)^5)^Count (order F) := by
  have h := GibbsLastUpdate.from_guarded_start (heat F) (η:=1/17) (by norm_num) (by norm_num)
    (GibbsHeatCoins.patch_minor _) _ _ Finset.univ (fun i _ j _ => separate _ i j) _ (forbids F) _
    (reference F) (necessary F) _ tail (sweep_away F) (fun i _ => sweep_covers _ i)
  simpa only [site_card,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h

theorem raw (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t)
    (tail : List (Spin (order (ParsimoniousCNF.verifierCNF V x w t)))) :
    let F := ParsimoniousCNF.verifierCNF V x w t
    ((∃ s,Better F s) ↔ Thermal.Accepts V x w t) ∧
    GibbsLastUpdate.ever (heat F) (Better F) (sweep (order F)++tail) (reference F) ≤
      (tail.length+1 : ℝ)*(1-(1/17:ℝ)^5)^Count (order F) := by
  dsimp only
  refine ⟨?_,first_hit _ _⟩
  let F := ParsimoniousCNF.verifierCNF V x w t
  exact (SignedCut.improves_iff (IsingImprovement.graph F) (reference F)).symm.trans (IsingImprovement.cut_iff_accepts V x w t total)

theorem one_step_control (n : ℕ) (tail : List (Spin (order (FirstSymbolControl.formula true n)))) :
    let F := FirstSymbolControl.formula true n
    (∃ s,Better F s) ∧ GibbsLastUpdate.ever (heat F) (Better F) (sweep (order F)++tail) (reference F) ≤
      (tail.length+1 : ℝ)*(1-(1/17:ℝ)^5)^Count (order F) := by
  dsimp only
  refine ⟨?_,first_hit _ _⟩
  let F := FirstSymbolControl.formula true n
  have cut := (IsingImprovementRadius.one_step_control n).1
  exact (SignedCut.improves_iff (IsingImprovement.graph F) (reference F)).mp
    ⟨_,cut ▸ (by decide : (-2:ℤ)<0)⟩

end
end PhysicalPnp.VerifierScheduledDefects
