import PhysicalPnp.SignedCutQuotientExamples
import PhysicalPnp.SignedCutQubitLattice
import PhysicalPnp.FirstSymbolControl

/-! Insert the fixed five-preparation control into any verifier's source
records, then route the whole list as one two-track apparatus. Acceptance
is preserved but the sum of independently optimized bond biases is a fixed
negative number on every word. -/

namespace PhysicalPnp.SignedCutQubitPadding

open SignedCut (Network)
open SignedCutPairRouting (score)
open IsingListPatch (Source ofNumbering)
open SignedCutQuotient (sourceWeight physicalWeight)
open LocalReferenceSpin (Formula)
open SignedCutSpindle (ising flat)

def append (G : Network V E) (H : Network W B) : Network (V ⊕ W) (E ⊕ B) :=
  ⟨Sum.elim (Sum.inl ∘ G.left) (Sum.inr ∘ H.left),Sum.elim (Sum.inl ∘ G.right) (Sum.inr ∘ H.right),
   Sum.elim G.negative H.negative⟩

theorem append_weight [Fintype E] [Fintype B] (G : Network V E) (H : Network W B) (x : V→Bool) (y : W→Bool)
    (S : V ⊕ W→Bool) : SignedCut.weight (append G H) (Sum.elim x y) S=
      SignedCut.weight G x (S ∘ Sum.inl)+SignedCut.weight H y (S ∘ Sum.inr) := by
  simp [SignedCut.weight,Fintype.sum_sum_type,SignedCut.crosses,SignedCut.polarity,SignedCut.cost,append,Function.comp_def]

theorem append_score [Fintype E] [Fintype B] (G : Network V E) (H : Network W B) (x : V→Bool) (y : W→Bool)
    (D : (V ⊕ W)→(V ⊕ W)→ℝ) : score (append G H) (Sum.elim x y) D=
      score G x (fun a b => D (.inl a) (.inl b))+score H y (fun a b => D (.inr a) (.inr b)) := by
  simp [score,Fintype.sum_sum_type,SignedCut.polarity,SignedCut.cost,append,Function.comp_def]

def numbered (G : Network V E) (v : V ≃ Fin n) (e : E ≃ Fin m) : Source n m :=
  ofNumbering v e G.left G.right G.negative

theorem numbered_weight [Fintype E] (G : Network V E) (v : V ≃ Fin n) (e : E ≃ Fin m)
    (x : V→Bool) (u : Fin n→Bool) :
    sourceWeight (numbered G v e) (x ∘ v.symm) u=SignedCut.weight G x (u ∘ v) := by
  simpa [sourceWeight,numbered,ofNumbering,SignedCut.ofListSource,SignedCut.weight,SignedCut.crosses,SignedCut.polarity,SignedCut.cost] using
    e.symm.sum_comp (fun b => if SignedCut.crosses G (u ∘ v) b then SignedCut.polarity G x b else 0)

theorem numbered_score [Fintype E] (G : Network V E) (v : V ≃ Fin n) (e : E ≃ Fin m) (x : V→Bool) (D : V→V→ℝ) :
    score (SignedCut.ofListSource (numbered G v e)) (x ∘ v.symm) (fun a b => D (v.symm a) (v.symm b))=score G x D := by
  simpa [numbered,ofNumbering,SignedCut.ofListSource,score,SignedCut.polarity,SignedCut.cost] using
    e.symm.sum_comp (fun b => (SignedCut.polarity G x b:ℝ)*D (G.left b) (G.right b))

abbrev Old (F : Formula d) := Fin (IsingSelectorRecords.n F)
abbrev OldBond (F : Formula d) := Fin (IsingSelectorRecords.m F)
def vertices (F : Formula d) := ((Equiv.refl (Old F)).sumCongr SignedCutQubitLattice.vertices).trans finSumFinEquiv
def records (F : Formula d) := ((Equiv.refl (OldBond F)).sumCongr SignedCutQubitLattice.records).trans finSumFinEquiv
def original (F : Formula d) := SignedCut.ofListSource (IsingTwoTrackVerifier.source F)
def combined (F : Formula d) := append (original F) (ising 3)
def source (F : Formula d) := numbered (combined F) (vertices F) (records F)
def reference (F : Formula d) := Sum.elim (SignedCutQuotientExamples.standbySource F) (flat 3) ∘ (vertices F).symm
def label (F : Formula d) : Old F ⊕ SignedCutSpindle.Vertex 3 → SignedCutSpindle.Vertex 3 := Sum.elim (fun _ => .inl false) id
def physicalLabel (F : Formula d) := label F ∘ (vertices F).symm ∘ SignedCutPairRouting.label (source F)
abbrev order (F : Formula d) := IsingListPatch.order (IsingSelectorRecords.n F+5) (IsingSelectorRecords.m F+10)

theorem order_eq (F : Formula d) : order F=IsingTwoTrackVerifier.order F+25 := by
  unfold order IsingTwoTrackVerifier.order IsingListPatch.order
  omega

theorem verifier_area (V : Machine) (w t : Polynomial ℕ) (x : Word) :
    let F := ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)
    let R := (PlanarVerifierReadout.resourcePolynomial V w t).eval x.length
    Fintype.card (IsingPatchLayout.Rectangle (order F))≤45*(27*R+27)^4 := by
  dsimp only
  let F := ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)
  let R := (PlanarVerifierReadout.resourcePolynomial V w t).eval x.length
  have size := IsingSelectorRecords.verifier_size V w t x
  change IsingSelectorRecords.n F≤5*R ∧ IsingSelectorRecords.m F≤11*R+1 at size
  have pos : 0<order F := by rw [order_eq]; omega
  have upper : order F≤27*R+27 := by
    change IsingSelectorRecords.n F+5+2*(IsingSelectorRecords.m F+10)≤_
    omega
  exact (IsingSpatialWitness.area_bound _ pos).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left upper _))

theorem improves_iff (F : Formula d) :
    (∃ S,physicalWeight (source F) (reference F) S<0) ↔ ∃ S,IsingImprovement.weight F S<0 := by
  rw [SignedCutQuotient.negative_iff,SignedCutQuotientExamples.standby_negative]
  let x := SignedCutQuotientExamples.standbySource F
  have eq (u) : sourceWeight (source F) (reference F) u=
      SignedCut.weight (original F) x (u ∘ vertices F ∘ Sum.inl)+SignedCut.weight (ising 3) (flat 3) (u ∘ vertices F ∘ Sum.inr) := by
    change sourceWeight (numbered _ _ _) (Sum.elim x (flat 3) ∘ (vertices F).symm) u=_
    rw [numbered_weight,combined,append_weight]
    rfl
  constructor
  · rintro ⟨u,low⟩
    rw [eq] at low
    have safe := SignedCutQubitSpindle.stable (u ∘ vertices F ∘ Sum.inr)
    exact ⟨u ∘ vertices F ∘ Sum.inl,by change SignedCut.weight (original F) x _<0; linarith⟩
  · rintro ⟨u,low⟩
    let v := Sum.elim u (fun _ : SignedCutSpindle.Vertex 3 => false) ∘ (vertices F).symm
    refine ⟨v,?_⟩
    rw [eq]
    have back : v ∘ vertices F=Sum.elim u (fun _ => false) := funext fun i => by simp [v]
    rw [← Function.comp_assoc,← Function.comp_assoc,back]
    simpa [SignedCut.weight,SignedCut.crosses,Function.comp_def,original,x,sourceWeight] using low

theorem raw_acceptance (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) :
    let F := ParsimoniousCNF.verifierCNF V x w t
    (∃ S,physicalWeight (source F) (reference F) S<0) ↔ Thermal.Accepts V x w t :=
  (improves_iff _).trans (IsingImprovement.cut_iff_accepts V x w t total)

def language (V : Machine) (w t : Polynomial ℕ) : Language := fun x =>
  let F := ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)
  decide (∃ S,physicalWeight (source F) (reference F) S<0)

theorem language_eq (V : Machine) (w t : Polynomial ℕ) : language V w t=IsingImprovement.language V w t := by
  funext x
  unfold language IsingImprovement.language
  apply decide_eq_decide.mpr
  exact improves_iff (ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length))

theorem p_equals_np_iff : PEqualsNP ↔ ∀ (V : Machine) (w t : Polynomial ℕ),
    (∀ x,Thermal.TotalAt V x (w.eval x.length) (t.eval x.length)) → InP (language V w t) := by
  simp only [language_eq,IsingImprovement.p_equals_np_iff_improvement]

noncomputable def pairScore (F : Formula d) := score (SignedCutQuotient.graph (source F)) (IsingListPatch.lift (source F) (reference F))
    (fun a b => SignedCutQubitLattice.distance (physicalLabel F a) (physicalLabel F b))

theorem false_signal (F : Formula d) : pairScore F= -4/5 := by
  let D := fun a b => SignedCutQubitLattice.distance (label F a) (label F b)
  let T := fun a b => D ((vertices F).symm a) ((vertices F).symm b)
  have sym (a b) : T a b=T b a := SignedCutQubitLattice.distance_symm _ _
  have diag (a) : T a a=0 := SignedCutQubitLattice.distance_diag _
  change score _ _ (fun a b => T (SignedCutPairRouting.label (source F) a) (SignedCutPairRouting.label (source F) b))=_
  rw [SignedCutPairRouting.twice (source F) (reference F) T sym diag]
  change 2*score (SignedCut.ofListSource (numbered _ _ _)) (_ ∘ (vertices F).symm) (fun a b => D ((vertices F).symm a) ((vertices F).symm b))=_
  rw [numbered_score,combined,append_score]
  have fixed : score (original F) (SignedCutQuotientExamples.standbySource F) (fun a b => D (.inl a) (.inl b))=0 := by
    simp [score,D,label,SignedCutQubitLattice.distance_diag]
  rw [fixed,zero_add]
  change 2*score (ising 3) (flat 3) SignedCutQubitLattice.distance=_
  have spindle : score (ising 3) (flat 3) SignedCutQubitLattice.distance= -2/5 := by
    simpa only [score,SignedCutQubitLattice.distance_record,SignedCutQubitSpindle.signed] using SignedCutQubitSpindle.optimal_score
  rw [spindle]
  norm_num

theorem one_step_no (k : ℕ) :
    let F := FirstSymbolControl.formula false k
    (∀ S,0≤physicalWeight (source F) (reference F) S) ∧ pairScore F= -4/5 := by
  let F := FirstSymbolControl.formula false k
  refine ⟨fun S => ?_,false_signal F⟩
  by_contra! low
  have hit := (IsingImprovement.cuts_iff F).mp ((improves_iff F).mp ⟨S,low⟩)
  have positive := Fintype.card_pos_iff.mpr hit
  rw [FirstSymbolControl.models] at positive
  simp at positive

theorem pairwise_attained (F : Formula d) (a b) :
    let i := physicalLabel F a
    let j := physicalLabel F b
    (∀ E,|SignedCutQubitSpindle.value E i-SignedCutQubitSpindle.value E j|≤SignedCutQubitLattice.distance i j) ∧
    ∃ E,|SignedCutQubitSpindle.value E i-SignedCutQubitSpindle.value E j|=SignedCutQubitLattice.distance i j :=
  ⟨fun E => SignedCutQubitLattice.upper_pair E _ _,_,SignedCutQubitLattice.attained_pair _ _⟩

end PhysicalPnp.SignedCutQubitPadding
