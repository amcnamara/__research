import PhysicalPnp.TourSwitchTranslationChart
import PhysicalPnp.TourSwitchSATSuccessor

/-! A ring has one exceptional first layer and a suffix of signed affine
layers. A public edge can offer two destinations at every lane. Injectivity
forces a single choice on the exceptional layer whenever its two tables
agree or their relative permutation is a full cycle. -/
namespace PhysicalPnp.TourSwitchExceptionalGraph

open Equiv Equiv.Perm TourSwitchLayers
open TourSwitchTranslation (Lane Layer Motion Vertex linked)

abbrev Pair (s : ℕ) := Bool → Perm (Lane s)

/-- At the exceptional layer use an arbitrary permutation or that permutation
after a unit rotation on source lanes. -/
def rotated (p : Perm (Lane s)) : Pair s := fun f => if f then p * finRotate (s+1) else p

def LinkedPair (p : Pair s) : Prop :=
  p false = p true ∨ ((p false)⁻¹ * p true).IsCycleOn Set.univ

theorem rotated_linked (p : Perm (Lane s)) : LinkedPair (rotated p) := by
  right
  simpa [rotated] using TourSwitchSAT.rotation_cycle (s+1)

/-- An injective matching in the union of these two bipartite matchings
equals one entire matching. This also covers a single lane. -/
theorem uniform_pair (p : Pair s) (good : LinkedPair p) (g : Lane s → Lane s)
    (inj : Function.Injective g) (legal : ∀ a, g a = p false a ∨ g a = p true a) :
    ∃ f : Bool, ∀ a, g a = p f a := by
  rcases good with same | cyclic
  · exact ⟨false, fun a => (legal a).elim id (fun h => same ▸ h)⟩
  let r := (p false)⁻¹ * p true
  have twist (a : Lane s) : p false (r a) = p true a := (p false).apply_symm_apply _
  by_cases changed : ∃ a, g a ≠ p false a
  · obtain ⟨a, changed⟩ := changed
    have next (j : Lane s) (h : g j ≠ p false j) : g (r j) ≠ p false (r j) := by
      intro fixed
      have second := (legal j).resolve_left h
      have eq : r j = j := inj (fixed.trans ((twist j).trans second.symm))
      exact h (second.trans ((twist j).symm.trans (congrArg (p false) eq)))
    have visit (t : ℕ) : g ((r^t) a) ≠ p false ((r^t) a) := by
      induction t with
      | zero => exact changed
      | succ t ih => rw [pow_succ', mul_apply]; exact next _ ih
    refine ⟨true, fun j => (legal j).resolve_left ?_⟩
    obtain ⟨t, _, reach⟩ := (cyclic.2 (Set.mem_univ a) (Set.mem_univ j)).exists_pow_eq'
    exact reach ▸ visit t
  · exact ⟨false, fun a => by_contra (fun h => changed ⟨a,h⟩)⟩

/-- First the exceptional arrow, then one chosen arrow from each suffix
layer, in physical encounter order. -/
def transitions (p : Pair s) (cs : Fin b → Layer s) (f : Bool) (fs : Fin b → Bool) :
    Fin (b+1) → Perm (Lane s) :=
  Fin.cons (p f) (fun i => ((cs i).motion (fs i)).perm)

def edge (p : Pair s) (cs : Fin b → Layer s) (u v : Vertex b s) : Bool := decide
  (v.1 = finRotate (b+1) u.1 ∧
    (v.2 = transitions p cs false (fun _ => false) u.1 u.2 ∨
     v.2 = transitions p cs true (fun _ => true) u.1 u.2))

def path (p : Pair s) (cs : Fin b → Layer s) (f : Bool) (fs : Fin b → Bool) :
    Perm (Vertex b s) := lift (transitions p cs f fs)

def Cover (p : Pair s) (cs : Fin b → Layer s) (q : Perm (Vertex b s)) : Prop :=
  ∀ u, edge p cs u (q u) = true

def Tour (p : Pair s) (cs : Fin b → Layer s) : Prop :=
  ∃ q, Cover p cs q ∧ q.IsCycleOn Set.univ

theorem path_cover (p : Pair s) (cs : Fin b → Layer s) (f : Bool) (fs : Fin b → Bool) :
    Cover p cs (path p cs f fs) := by
  rintro ⟨i,a⟩
  apply decide_eq_true
  refine ⟨rfl,?_⟩
  change transitions p cs f fs i a = _ ∨ transitions p cs f fs i a = _
  induction i using Fin.cases with
  | zero => cases f <;> simp [transitions]
  | succ j => cases h : fs j <;> simp [transitions,h]

/-- The edge test alone suffices to extract all layer choices of any
successor permutation, even if parallel offers coincide. -/
theorem extract (p : Pair s) (cs : Fin b → Layer s) (first : LinkedPair p)
    (good : ∀ i, linked (cs i) = true) (q : Perm (Vertex b s)) (cover : Cover p cs q) :
    ∃ f fs, q = path p cs f fs := by
  have row (i) (a : Lane s) := of_decide_eq_true (cover (i,a))
  have inj (i : Fin (b+1)) : Function.Injective (fun a : Lane s => (q (i,a)).2) := by
    intro a z eq
    exact congrArg Prod.snd (q.injective (Prod.ext ((row i a).1.trans (row i z).1.symm) eq))
  obtain ⟨f,hf⟩ := uniform_pair p first _ (inj 0) (fun a => by simpa [transitions] using (row 0 a).2)
  have suffix (i : Fin b) : ∃ z : Bool, ∀ a, (q (i.succ,a)).2 = ((cs i).motion z).perm a := by
    apply TourSwitchTranslation.uniform (cs i) (good i) _ (inj i.succ)
    intro a
    simpa [transitions] using (row i.succ a).2
  choose fs hfs using suffix
  refine ⟨f,fs,Equiv.ext ?_⟩
  rintro ⟨i,a⟩
  refine Prod.ext (row i a).1 ?_
  change (q (i,a)).2 = transitions p cs f fs i a
  induction i using Fin.cases with
  | zero => exact hf a
  | succ j => exact hfs j a

theorem lap_eq (p : Pair s) (cs : Fin b → Layer s) (f : Bool) (fs : Fin b → Bool) :
    lap (transitions p cs f fs) = (TourSwitchTranslation.trace cs fs).perm * p f := by
  rw [lap_list,List.ofFn_succ,runList,TourSwitchTranslation.trace_perm]
  simp [transitions]

theorem path_tour (p : Pair s) (cs : Fin b → Layer s) (f : Bool) (fs : Fin b → Bool) :
    (path p cs f fs).IsCycleOn Set.univ ↔
      ((TourSwitchTranslation.trace cs fs).perm * p f).IsCycleOn Set.univ := by
  rw [path,TourSwitchLayers.tour_iff,lap_eq]

/-- Any labeling of the graph vertices is permitted. The representation
hypothesis checks public adjacency for every source and destination. -/
def Presents (A : TourSwitchParse.Matrix n) (e : Vertex b s ≃ Fin n)
    (p : Pair s) (cs : Fin b → Layer s) : Prop :=
  ∀ u v, A (e u) (e v) = edge p cs u v

theorem transfer {A : TourSwitchParse.Matrix n} {e : Vertex b s ≃ Fin n}
    {p : Pair s} {cs : Fin b → Layer s} (rep : Presents A e p cs) (q : Perm (Vertex b s)) :
    TourSwitchParse.Cover A (e.permCongr q) ↔ Cover p cs q := by
  constructor
  · intro legal u
    rw [← rep u (q u)]
    simpa [Equiv.permCongr_apply] using legal (e u)
  · intro legal i
    obtain ⟨u,rfl⟩ := e.surjective i
    simpa [Equiv.permCongr_apply] using (rep u (q u)).trans (legal u)

theorem chart_iff {A : TourSwitchParse.Matrix n} {e : Vertex b s ≃ Fin n}
    {p : Pair s} {cs : Fin b → Layer s} (rep : Presents A e p cs) :
    TourSwitchRawBranch.Hamiltonian A ↔ Tour p cs := by
  constructor
  · rintro ⟨v,legal,tour⟩
    obtain ⟨q,rfl⟩ := e.permCongr.surjective v
    exact ⟨q,(transfer rep q).1 legal,(TourSwitchPresentation.conjugate_tour e q).1 tour⟩
  · rintro ⟨q,legal,tour⟩
    exact ⟨_,(transfer rep q).2 legal,(TourSwitchPresentation.conjugate_tour e q).2 tour⟩

end PhysicalPnp.TourSwitchExceptionalGraph
