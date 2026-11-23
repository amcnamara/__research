import PhysicalPnp.SignedCutPairRouting
import PhysicalPnp.SignedCutQubitSpindle

/-! The ten signed records of the five-preparation spindle on the two-track
square patch. A common measurement is a site field. Each pair optimum has
its own attaining measurement, and the sum of those optima has negative score. -/
namespace PhysicalPnp.SignedCutQubitLattice

open SignedCutPairRouting (score Table)
open SignedCutSpindle (Vertex Bond ising flat)
open FlaggedQubit (Effect)
open SignedCutQubitSpindle (value target)

def vertices : Vertex 3 ≃ Fin 5 := (finTwoEquiv.symm.sumCongr (Equiv.refl _)).trans finSumFinEquiv

def records : Bond 3 ≃ Fin 10 :=
  let spoke := (finTwoEquiv.symm.prodCongr (Equiv.refl (Fin 3))).trans finProdFinEquiv
  (spoke.sumCongr (finSuccEquiv 3).symm).trans finSumFinEquiv

def source := IsingListPatch.ofNumbering vertices records (ising 3).left (ising 3).right (ising 3).negative
def reference : Fin 5 → Bool := fun _ => false
abbrev Site := SignedCutPairRouting.Site 5 10
abbrev UnitBond := IsingPatchLayout.Bond (IsingListPatch.order 5 10)
def graph := SignedCutQuotient.graph source
def physicalReference := IsingListPatch.lift source reference
def label (v : Site) := vertices.symm (SignedCutPairRouting.label source v)

theorem flat_reference (v : Site) : physicalReference v = false := by
  rw [physicalReference, SignedCutPairRouting.copy]; rfl

private theorem source_score (D : Table (Vertex 3)) :
    score (SignedCut.ofListSource source) reference (fun i j => D (vertices.symm i) (vertices.symm j)) =
      score (ising 3) (flat 3) D := by
  simpa [score, source, IsingListPatch.ofNumbering, SignedCut.ofListSource, reference, flat,
    SignedCut.polarity, SignedCut.cost] using records.symm.sum_comp
    (fun b => (SignedCut.polarity (ising 3) (flat 3) b : ℝ)*D ((ising 3).left b) ((ising 3).right b))

private theorem source_weight (u : Fin 5 → Bool) :
    SignedCutQuotient.sourceWeight source reference u = SignedCut.weight (ising 3) (flat 3) (u ∘ vertices) := by
  simpa [SignedCutQuotient.sourceWeight, SignedCut.weight, SignedCut.crosses, source, IsingListPatch.ofNumbering,
    SignedCut.ofListSource, reference, flat, SignedCut.polarity, SignedCut.cost] using records.symm.sum_comp
      (fun b => if SignedCut.crosses (ising 3) (u ∘ vertices) b then SignedCut.polarity (ising 3) (flat 3) b else 0)

theorem pulled_score (D : Table (Vertex 3)) (sym : ∀ a b, D a b = D b a) (diag : ∀ a, D a a = 0) :
    score graph physicalReference (fun a b => D (label a) (label b)) = 2*score (ising 3) (flat 3) D := by
  exact (SignedCutPairRouting.twice source reference (fun i j => D (vertices.symm i) (vertices.symm j))
    (fun i j => sym _ _) (fun i => diag _)).trans (congrArg (2 * ·) (source_score D))

theorem stable (S : Site → Bool) : 0 ≤ SignedCut.weight graph physicalReference S := by
  have h := SignedCutQuotient.project_weight source reference S
  rw [source_weight] at h
  exact (by have := SignedCutQubitSpindle.stable (SignedCutQuotient.project source reference S ∘ vertices); omega :
    0 ≤ 2*SignedCut.weight (ising 3) (flat 3) (SignedCutQuotient.project source reference S ∘ vertices)).trans h

/-- The odd spindle with three rim vertices contains exactly one record for
every pair of distinct preparations. Return that record in either orientation. -/
def pair (a b : Vertex 3) : Option (Bond 3) :=
  if a=b then none else
  match a, b with
  | .inl _, .inl _ => some (.inr none)
  | .inl f, .inr i | .inr i, .inl f => some (.inl (f,i))
  | .inr i, .inr j => some (.inr (some (if finRotate 3 i = j then i else j)))

theorem pair_symm : ∀ a b, pair a b=pair b a := by decide +kernel
theorem pair_none : ∀ a b, pair a b=none ↔ a=b := by decide +kernel
theorem pair_source : ∀ e : Bond 3, pair ((ising 3).left e) ((ising 3).right e) = some e := by decide +kernel
theorem pair_ends : ∀ a b e, pair a b = some e →
    (a = (ising 3).left e ∧ b = (ising 3).right e) ∨ (a = (ising 3).right e ∧ b = (ising 3).left e) := by
  decide +kernel

noncomputable def distance (a b : Vertex 3) : ℝ := (pair a b).elim 0 target

theorem distance_symm (a b : Vertex 3) : distance a b = distance b a := by rw [distance, pair_symm]; rfl
theorem distance_diag (a : Vertex 3) : distance a a = 0 := by simp [distance, pair]
theorem distance_record (e : Bond 3) : distance ((ising 3).left e) ((ising 3).right e) = target e := by
  simp [distance, pair_source]

noncomputable def targetTable (a b : Site) := distance (label a) (label b)
noncomputable def reading (E : Effect) (a : Site) := value E (label a)

theorem optimal_score : score graph physicalReference targetTable = -4/5 := by
  rw [show score graph physicalReference targetTable = 2*score (ising 3) (flat 3) distance from
    pulled_score distance distance_symm distance_diag]
  have src : score (ising 3) (flat 3) distance = SignedCutQubitSpindle.signed target := by
    simp only [score, distance_record, SignedCutQubitSpindle.signed]
  rw [src, SignedCutQubitSpindle.optimal_score]
  norm_num

theorem normalized_score : score graph physicalReference targetTable / 2 = -2/5 := by rw [optimal_score]; norm_num

theorem upper_pair (E : Effect) (a b : Vertex 3) : |value E a - value E b| ≤ distance a b := by
  cases h : pair a b with
  | none =>
    have eq := (pair_none a b).1 h
    subst b; simp [distance_diag]
  | some e =>
    have bound := SignedCutQubitSpindle.upper E e
    rw [distance, h]
    rcases pair_ends _ _ _ h with ⟨ha, hb⟩|⟨ha, hb⟩
    · simpa only [ha, hb, Option.elim_some] using bound
    · rw [ha, hb, abs_sub_comm]
      exact bound

noncomputable def pairTest (a b : Vertex 3) : Effect := (pair a b).elim FlaggedQubit.flagTest SignedCutQubitSpindle.best

theorem attained_pair (a b : Vertex 3) : |value (pairTest a b) a - value (pairTest a b) b| = distance a b := by
  cases h : pair a b with
  | none =>
    have eq := (pair_none a b).1 h
    subst b; simp [distance_diag]
  | some e =>
    simp only [pairTest, distance, h, Option.elim_some]
    rcases pair_ends _ _ _ h with ⟨ha, hb⟩|⟨ha, hb⟩
    · rw [ha, hb]; exact SignedCutQubitSpindle.attained e
    · rw [ha, hb, abs_sub_comm]; exact SignedCutQubitSpindle.attained e

theorem bond_maximum (e : UnitBond) :
    let a := (IsingPatchLayout.ends e).1
    let b := (IsingPatchLayout.ends e).2
    (∀ E : Effect, |reading E a - reading E b| ≤ targetTable a b) ∧
    ∃ E : Effect, |reading E a - reading E b| = targetTable a b :=
  ⟨fun E => upper_pair E _ _, _, attained_pair _ _⟩

/-- For a common detector, all signed terms are from one jointly defined
scalar field. The same nonnegativity holds for arbitrary bounded site fields. -/
theorem scalar_nonnegative (u : Site → ℝ) (band : SignedCutField.InBand 1 u) :
    0 ≤ score graph physicalReference (fun a b => |u a-u b|) := by
  simpa only [Int.cast_zero, mul_zero] using SignedCutField.binary_lower graph physicalReference 0 stable zero_lt_one u band

theorem common_nonnegative (E : Effect) :
    0 ≤ score graph physicalReference (fun a b => |reading E a-reading E b|) :=
  scalar_nonnegative _ (fun a => SignedCutQubitSpindle.band E (label a))

theorem no_common_bonds (E : Effect) : ¬∀ e : UnitBond,
    |reading E (graph.left e)-reading E (graph.right e)| = targetTable (graph.left e) (graph.right e) := by
  intro same
  have eq : score graph physicalReference (fun a b => |reading E a-reading E b|) =
      score graph physicalReference targetTable := Finset.sum_congr rfl (fun e _ => congrArg (_ * ·) (same e))
  have h := common_nonnegative E
  rw [eq, optimal_score] at h
  norm_num at h

private noncomputable def indicator (e : Bond 3) (a b : Vertex 3) : ℝ :=
  if pair a b = some e then 1 else 0

/-- Every logical record appears between the preparation labels of some
actual nearest-neighbor bond. Otherwise its pair indicator would have zero
physical score, contradicting the nonzero signed source coefficient. -/
theorem represented (e : Bond 3) : ∃ b : UnitBond,
    pair (label (graph.left b)) (label (graph.right b)) = some e := by
  by_contra! absent
  have sym (a b) : indicator e a b = indicator e b a := by rw [indicator, pair_symm]; rfl
  have diag (a) : indicator e a a = 0 := by simp [indicator, pair]
  have phys : score graph physicalReference (fun a b => indicator e (label a) (label b)) = 0 := by
    simp [score, indicator, absent]
  have src : score (ising 3) (flat 3) (indicator e) = (SignedCut.polarity (ising 3) (flat 3) e : ℝ) := by
    simp [score, indicator, pair_source, mul_ite]
  rw [pulled_score _ sym diag, src] at phys
  unfold SignedCut.polarity at phys
  split at phys <;> norm_num at phys

theorem site_capacity (p : IsingPatchLayout.Point) :
    (Finset.univ.filter (fun v : Site => IsingPatchLayout.position v=p)).card ≤ 2 ∧
      (IsingPatchLayout.siteBonds (IsingListPatch.order 5 10) p).card ≤ 4 :=
  ⟨IsingPatchLayout.site_capacity p, IsingPatchLayout.site_degree _ p⟩

theorem area : Fintype.card (IsingPatchLayout.Rectangle (IsingListPatch.order 5 10)) = 6567525 := by
  rw [IsingPatchLayout.area]; decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2400000 in
theorem counts : Fintype.card Site = 3265425 ∧ Fintype.card UnitBond = 3516600 := by
  constructor
  · simp only [Site, SignedCutPairRouting.Site, IsingPatchLayout.Spin, IsingPatchLayout.Store, IsingPatchLayout.Side,
      Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
    decide +kernel
  · simp only [UnitBond, IsingPatchLayout.Bond, IsingPatchLayout.Horizontal, IsingPatchLayout.Vertical,
      IsingPatchLayout.CableBond, IsingPatchLayout.Side, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma,
      Fintype.card_fin, IsingPatchLayout.steps_eq]
    decide +kernel

end PhysicalPnp.SignedCutQubitLattice
