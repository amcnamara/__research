import PhysicalPnp.VerifierMaskRigidityRaw
import PhysicalPnp.VerifierMaskHornGraphSharp
import PhysicalPnp.VerifierMaskHornGraphBudget
import PhysicalPnp.VerifierMaskHornRecoveryWork
import PhysicalPnp.VerifierCoverSearchWork
import PhysicalPnp.VerifierCoverRelax

/-! A complete witness finder below a physical multiplicity threshold.
The cut search first finds any small deletion set into renamable Horn.
All assignments to this one set are then tried on the original clauses.
The algorithm never receives a satisfying model or a set of exceptions. -/
namespace PhysicalPnp.VerifierMaskHornSelect

open Std.Sat
open VerifierMaskHornGraph
open VerifierCoverRelax (integral selected cost Feasible)
open VerifierCoverSearch (Certified Target)

private theorem certificate (E : VerifierCoverRelax.Edges n) : Certified E (VerifierCoverRelax.solve E) :=
  ⟨fun p u h => ⟨VerifierCoverRelax.solve_feasible E p u h,VerifierCoverRelax.solve_minimal E p u h⟩,
   fun p u hu => (VerifierCoverRelax.solve_isSome_iff E p).mpr ⟨u,hu⟩⟩

private theorem true_edge : ∀ a b : Bool, (2 ≤ (VerifierCoverRelax.label a).val+(VerifierCoverRelax.label b).val) ↔
    a=true ∨ b=true := by decide

private theorem integer_iff (E : VerifierCoverRelax.Edges n) (K : ℕ) (a : Fin n → Bool) :
    Target E (fun _=>none) (2*K) a ↔
    (∀e∈E, e.1∈selected a ∨ e.2∈selected a) ∧ (selected a).card≤K := by
  simp [Target,Feasible,integral,selected,true_edge,VerifierCoverRelax.cost_integral]

def coverReport (F : CNF (Fin v)) (k : ℕ) :=
  VerifierCoverSearch.run (VerifierCoverRelax.solve (numberedEdges F)) (2*(v+k))

def cover (F : CNF (Fin v)) (k : ℕ) : Option (Finset (Vertex v)) :=
  (coverReport F k).answer.map (fun a => signedCover (selected a))

theorem cover_sound (F : CNF (Fin v)) (k : ℕ) (C : Finset (Vertex v)) (hit : cover F k=some C) :
    Covers (edges F) C ∧ C.card≤v+k := by
  obtain ⟨a,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  have target := VerifierCoverSearch.sound (certificate (numberedEdges F)) _ a found
  obtain ⟨edges,card⟩ := (integer_iff ..).mp target
  exact ⟨(numbered_iff ..).mp edges,by simpa using card⟩

theorem cover_iff (F : CNF (Fin v)) (k : ℕ) :
    (cover F k).isSome=true ↔ ∃ C, Covers (edges F) C ∧ C.card≤v+k := by
  constructor
  · intro yes
    obtain ⟨C,hit⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨C,cover_sound F k C hit⟩
  · rintro ⟨C,valid,small⟩
    let a (i : Fin (v*2)) := decide (i∈numberedCover C)
    have rep : selected a=numberedCover C := by ext; simp [selected,a]
    have target := (integer_iff (numberedEdges F) (v+k) a).mpr (by
      rw [rep]
      exact ⟨(numbered_iff ..).mpr (by simpa using valid),by simpa using small⟩)
    obtain ⟨out,found⟩ := Option.isSome_iff_exists.mp (VerifierCoverSearch.complete (certificate _) _ a target)
    simp [cover,coverReport,found]

/-- Includes the root call and both child tests, including those followed
by a single persistent branch. This bound applies even on no instances. -/
theorem cover_probes (F : CNF (Fin v)) (k : ℕ) : (coverReport F k).probes≤1+4*v*4^k := by
  have bound := VerifierCoverSearch.probes_le (certificate (numberedEdges F)) (2*(v+k)) (2*v)
    (fun u good => numbered_half_lower F u good)
  have power : 2^(2*(v+k)-2*v)=4^k := by rw [show 2*(v+k)-2*v=2*k by omega,pow_mul]; rfl
  change _ ≤ _ at bound
  rw [power] at bound
  exact bound.trans_eq (by ring)

theorem deletion_bound (F : CNF (Fin v)) (k : ℕ) (C : Finset (Vertex v)) (hit : cover F k=some C) :
    (deletions C).card≤k := by
  obtain ⟨valid,small⟩ := cover_sound F k C hit
  have eq := (cover_decode F C valid).1
  omega

def dense (F : CNF (Fin v)) (k : ℕ) : Option (Vector Bool v) := do
  let C ← cover F k
  VerifierMaskHornRecovery.solve F (deletions C) (orientation C)

theorem dense_sound (F : CNF (Fin v)) (k : ℕ) (a : Vector Bool v) (yes : dense F k=some a) :
    F.eval a.get=true := by
  obtain ⟨C,_,hit⟩ := Option.bind_eq_some_iff.mp yes
  exact VerifierMaskHornRecovery.sound F (deletions C) (orientation C) a hit

theorem dense_iff (F : CNF (Fin v)) (k : ℕ) : (dense F k).isSome=true ↔
    (∃a,F.eval a=true) ∧ ∃ C,Covers (edges F) C ∧ C.card≤v+k := by
  cases picked : cover F k with
  | none =>
    have no : ¬∃ C,Covers (edges F) C ∧ C.card≤v+k := by
      intro exists_
      have := (cover_iff F k).mpr exists_
      simp [picked] at this
    simp [dense,picked,no]
  | some C =>
    have has := cover_sound F k C picked
    have good := (cover_decode F C has.1).2
    simpa [dense,picked,show ∃ C,Covers (edges F) C ∧ C.card≤v+k from ⟨C,has⟩] using
      VerifierMaskHornRecovery.complete F (deletions C) (orientation C) good

def recover (k : ℕ) (x : Word) : Option Word := do
  let p ← SpectralRawFormula.parse x
  let v ← dense p.formula k
  return VerifierMaskRigidity.fullMask x (SpectralRawFormula.extend p v.get)

theorem raw_iff {k : ℕ} {x : Word} {p : SpectralRawFormula.Packed}
    (parsed : SpectralRawFormula.parse x=some p) :
    (recover k x).isSome=true ↔ (∃a,p.formula.eval a=true) ∧
      ∃C,Covers (edges p.formula) C ∧ C.card≤p.names.length+k := by
  rw [←dense_iff]
  cases found : dense p.formula k <;> simp [recover,parsed,found]

theorem recover_sound (k : ℕ) (x w : Word) (found : recover k x=some w) : BinarySATVerifier.accepts x w=true := by
  cases parse : SpectralRawFormula.parse x with
  | none => simp [recover,parse] at found
  | some p =>
    cases solution : dense p.formula k with
    | none => simp [recover,parse,solution] at found
    | some v =>
      obtain ⟨F,raw,rfl⟩ := (SpectralRawFormula.parse_eq ..).mp parse
      have checked := dense_sound _ _ v solution
      have model : F.eval (SpectralRawFormula.extend (SpectralRawFormula.pack F) v.get)=true := by
        let A := SpectralRawFormula.extend (SpectralRawFormula.pack F) v.get
        have inverse : A ∘ (SpectralRawFormula.pack F).names.get = v.get := SpectralRawFormula.restrict_extend F v.get
        have lifted : ((SpectralRawFormula.pack F).formula.relabel (SpectralRawFormula.pack F).names.get).eval A=true := by
          rw [CNF.eval_relabel,inverse]
          exact checked
        rwa [SpectralRawFormula.restore F] at lifted
      have eq := VerifierMaskRigidity.fullMask_accepts x F raw _ model
      have written : VerifierMaskRigidity.fullMask x (SpectralRawFormula.extend (SpectralRawFormula.pack F) v.get)=w := by
        simpa [recover,parse,solution] using found
      exact written ▸ eq

/-- For any particular file satisfying the multiplicity bound this reader
decides raw SAT and emits a checked physical mask on yes. The bound need
only be supplied as a search budget, never tested by counting masks. -/
theorem small_fiber (k : ℕ) (x : Word) (small : Nat.card (VerifierProjectionLine.Fiber x true)<2^(k+2)-1) :
    (recover k x).isSome=true ↔ HistoryCNF.binarySATLanguage x=true := by
  constructor
  · intro yes
    obtain ⟨w,found⟩ := Option.isSome_iff_exists.mp yes
    exact (BinarySATGrammar.sat_iff x).mpr ⟨w,(BinarySATMembership.accepts_iff x w).mp (recover_sound k x w found)⟩
  · intro yes
    obtain ⟨p,parsed,a,sat⟩ := (SpectralRawFormula.parse_sat x).mp ((HistoryCNF.binarySATLanguage_correct x).mp yes)
    obtain ⟨v,found⟩ := Option.isSome_iff_exists.mp ((dense_iff p.formula k).mpr
      ⟨⟨a,sat⟩,dense_cover_sharp x p parsed a sat k small⟩)
    simp [recover,parsed,found]

end PhysicalPnp.VerifierMaskHornSelect
