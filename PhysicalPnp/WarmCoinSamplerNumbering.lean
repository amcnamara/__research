import PhysicalPnp.WarmCoinSamplerPrefix
import PhysicalPnp.IsingTwoTrackVerifier

/-! Print the complete public unit-bond lattice in a finite numbered format.
Both numberings sort the encodings of the actual finite spin and bond data.
Each spin state and each bond occurs once. -/
namespace PhysicalPnp.WarmCoinSamplerNumbering

open LocalReferenceSpin (Formula)
open IsingTwoTrackVerifier (order)
open IsingPatchLayout (Spin Bond Rectangle)
open WarmIsingInfluence (Simple)
open GibbsPatterns (neighbors)

variable {V J : Type*}
set_option synthInstance.maxSize 1500

def renameSource (G : SignedCut.Network V J) (v : V≃Fin n) (b : J≃Fin m) :=
  IsingListPatch.ofNumbering v b G.left G.right G.negative

def renamed (G : SignedCut.Network V J) (v : V≃Fin n) (b : J≃Fin m) :=
  SignedCut.ofListSource (renameSource G v b)

theorem renamed_energy [Fintype J] (G : SignedCut.Network V J) (v : V≃Fin n) (b : J≃Fin m) (x : Fin n→Bool) :
    SignedCut.energy (renamed G v b) x=SignedCut.energy G (x ∘ v) :=
  IsingListPatch.numbered_energy v b G.left G.right G.negative x

theorem renamed_simple (G : SignedCut.Network V J) (v : V≃Fin n) (b : J≃Fin m) (h : Simple G) :
    Simple (renamed G v b) where
  loopless e eq := h.loopless (b.symm e) (v.injective eq)
  unique_pair i j pair := b.symm.injective (h.unique_pair (b.symm i) (b.symm j)
    (pair.imp (fun p=>⟨v.injective p.1,v.injective p.2⟩) (fun p=>⟨v.injective p.1,v.injective p.2⟩)))

theorem renamed_degree [Fintype J] [DecidableEq V] (G : SignedCut.Network V J) (v : V≃Fin n) (b : J≃Fin m) (i : Fin n) :
    (neighbors (renamed G v b) i).card=(neighbors G (v.symm i)).card := by
  have eq : neighbors (renamed G v b) i=(neighbors G (v.symm i)).map b.toEmbedding := by
    ext e
    simp only [neighbors,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map_equiv,renamed,renameSource,
      SignedCut.ofListSource,IsingListPatch.ofNumbering,v.apply_eq_iff_eq_symm_apply]
  simp only [eq,Finset.card_map]

/-- The enumeration uses the sorted list of every concrete value and its
position in that list. Its inverse reads a list entry by number. -/
def vertexIndex (N : ℕ) : Spin N ≃ Fin (Fintype.card (Spin N)) := Encodable.fintypeEquivFin
def bondIndex (N : ℕ) : Bond N ≃ Fin (Fintype.card (Bond N)) := Encodable.fintypeEquivFin

abbrev vertices (F : Formula d) := Fintype.card (Spin (order F))
abbrev bonds (F : Formula d) := Fintype.card (Bond (order F))

def physical (F : Formula d) := SignedCut.ofPatch (IsingListPatch.cableSign (IsingTwoTrackVerifier.source F))

def numberedSource (F : Formula d) : IsingListPatch.Source (vertices F) (bonds F) :=
  renameSource (physical F) (vertexIndex _) (bondIndex _)

def network (F : Formula d) : SignedCut.Network (Fin (vertices F)) (Fin (bonds F)) :=
  SignedCut.ofListSource (numberedSource F)

def records (F : Formula d) : List (IsingListPatch.Record (vertices F)) := List.ofFn (numberedSource F).record

@[simp] theorem records_length (F : Formula d) : (records F).length=bonds F := List.length_ofFn

theorem records_get (F : Formula d) (i : Fin (bonds F)) :
    (records F)[i.val]'(by simpa only [records_length] using i.isLt)=(numberedSource F).record i := by
  exact List.getElem_ofFn (f:=(numberedSource F).record) (i:=i.val) (by simpa only [List.length_ofFn] using i.isLt)

theorem simple (F : Formula d) : Simple (network F) :=
  renamed_simple _ _ _ (WarmIsingInfluence.patch_simple _)

theorem degree (F : Formula d) (i : Fin (vertices F)) : (neighbors (network F) i).card≤4 :=
  (renamed_degree (physical F) (vertexIndex _) (bondIndex _) i).le.trans (IsingPatchLayout.degree _)

theorem records_nodup (F : Formula d) : (records F).Nodup := by
  rw [records,List.nodup_ofFn]
  intro i j eq
  exact (simple F).unique_pair i j (Or.inl ⟨congrArg IsingListPatch.Record.left eq,congrArg IsingListPatch.Record.right eq⟩)

def labels (F : Formula d) : (Fin (vertices F)→Bool) ≃ IsingTwoTrackVerifier.State F where
  toFun x j := x (vertexIndex (order F) j)
  invFun s i := s ((vertexIndex (order F)).symm i)
  left_inv x := by funext i; simp
  right_inv s := by funext j; simp

theorem energy_eq (F : Formula d) (x : Fin (vertices F)→Bool) :
    SignedCut.energy (network F) x=IsingTwoTrackVerifier.energy F (labels F x) :=
  (renamed_energy (physical F) (vertexIndex (order F)) (bondIndex (order F)) x).trans
    (SignedCut.ofPatch_energy _ (labels F x))

/-- Unchanged normalization at every rational fugacity, with no padding or
extra degrees of freedom. -/
theorem partition_eq (F : Formula d) (z : ℚ) :
    Gibbs.partition (SignedCut.energy (network F)) z=Gibbs.partition (IsingTwoTrackVerifier.energy F) z := by
  simp only [Gibbs.partition,energy_eq]
  exact (labels F).sum_comp (fun s=>z^IsingTwoTrackVerifier.energy F s)

private theorem site_bound (N : ℕ) : Fintype.card (Spin N)≤2*Fintype.card (Rectangle N) := by
  let whereAt (s : Spin N) := (IsingPatchLayout.place s,IsingPatchLayout.track s)
  have inj : Function.Injective whereAt := fun a b eq => IsingPatchLayout.layout_injective N
    (congrArg (fun t : Rectangle N × Bool=>((t.1.1.val,t.1.2.val),t.2)) eq)
  simpa only [Fintype.card_prod,Fintype.card_bool,Nat.mul_comm] using Fintype.card_le_of_injective whereAt inj

noncomputable def countPolynomial (V : Machine) (w t : Polynomial ℕ) : Polynomial ℕ :=
  90*(27*PlanarVerifierReadout.resourcePolynomial V w t+2)^4

/-- Numbered spins and emitted bonds are both bounded by the same explicit
polynomial for every raw input to a fixed verifier and its two public clocks. -/
theorem verifier_counts (V : Machine) (w t : Polynomial ℕ) (x : Word) :
    let F := ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)
    vertices F≤(countPolynomial V w t).eval x.length ∧ bonds F≤(countPolynomial V w t).eval x.length := by
  let F := ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)
  let r := (PlanarVerifierReadout.resourcePolynomial V w t).eval x.length
  have area : Fintype.card (Rectangle (order F))≤45*(27*r+2)^4 := IsingTwoTrackVerifier.verifier_area V w t x
  have scaled : 2*Fintype.card (Rectangle (order F))≤(countPolynomial V w t).eval x.length := by
    calc
      _ ≤ 2*(45*(27*r+2)^4) := Nat.mul_le_mul_left _ area
      _ = _ := by simp [countPolynomial,r]; ring
  exact ⟨(site_bound _).trans scaled,(IsingTwoTrackVerifier.bond_bound _).trans scaled⟩

end PhysicalPnp.WarmCoinSamplerNumbering
