import PhysicalPnp.WiringProjectiveSamplesCertificate

/-! Repeating contextual clauses and reordering both clauses and literal
occurrences preserves the false verdict and the rational four-dimensional
projective model through the ordinary binary SAT compiler. -/
namespace PhysicalPnp.WiringContextual.Family
open Std.Sat (CNF)
open WiringSATTriples (source)
open WiringProjective (IsProjection BoardModel)
open private lookup lookup_at lookup_projective no_empty from PhysicalPnp.WiringContextualRaw

/-- Every source clause is a rearrangement of an available clause. -/
def Uses (F G : CNF α) : Prop := ∀c∈F,∃d∈G,c.Perm d

theorem uses_refl (F : CNF α) : Uses F F := fun c h=>⟨c,h,.refl _⟩

private theorem eval_perm {c d : CNF.Clause α} (p : c.Perm d) (x : α→Bool) :
    c.eval x=true ↔ d.eval x=true := by
  simp only [CNF.Clause.eval,List.any_eq_true]
  exact ⟨fun ⟨a,h,h'⟩=>⟨a,p.mem_iff.mp h,h'⟩,fun ⟨a,h,h'⟩=>⟨a,p.mem_iff.mpr h,h'⟩⟩

theorem eval_of_uses {F G : CNF α} (copies : Uses F G) (x : α→Bool) (model : G.eval x=true) :
    F.eval x=true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨d,hd,perm⟩:=copies c hc
  exact (eval_perm perm x).mpr (List.all_eq_true.mp model d hd)

private def permuteLaw {c d : CNF.Clause α} (perm : c.Perm d) {P : α→Mat} (C : ClauseLaw d P) :
    ClauseLaw c P where
  toContext := C.toContext
  truth := C.truth
  satisfy k := (eval_perm perm _).mpr (C.satisfy k)
  agree l hl := C.agree l (perm.mem_iff.mp hl)

/-- Recover an actual three-outcome context for each presented clause by a
finite search of the original 120 clauses. -/
def copiedLaw {G : CNF ℕ} (copies : Uses G Raw.named) (c : CNF.Clause ℕ) (hc : c∈G) :
    ClauseLaw c Raw.numeric :=
  let test (d : CNF.Clause ℕ) := decide (c.Perm d)
  let owner:=Raw.named.find? test
  have hit : owner.isSome := List.find?_isSome.mpr (by simpa only [test,decide_eq_true_eq] using copies c hc)
  let d:=owner.get hit
  have atD : Raw.named.find? test=some d := (Option.some_get hit).symm
  have verified : test d=true := List.find?_some atD
  permuteLaw (of_decide_eq_true verified) (Raw.law d (List.mem_of_find?_eq_some atD))

theorem nonempty {G : CNF ℕ} (copies : Uses G Raw.named) : []∉G := by
  intro h
  obtain ⟨d,hd,per⟩:=copies _ h
  exact no_empty (per.nil_eq ▸ hd)

theorem packed {w : Word} {G : CNF ℕ} (parsed : HistoryCNF.parse w=some G) (nonempty_ : []∉G) :
    source w=SpectralRawFormula.pack G := by
  have ok : []∉(SpectralRawFormula.pack G).formula := by
    intro h
    apply nonempty_
    rw [←SpectralRawFormula.restore G]
    exact List.mem_map.mpr ⟨[],h,rfl⟩
  simp [source,SpectralRawFormula.parse,parsed,WiringSATTriples.clean,ok]

/-- A successful raw parse transports compatible local measurements through
the actual packed-name directory and through all printed triples. -/
theorem lift_laws {w : Word} {G : CNF ℕ} (parsed : HistoryCNF.parse w=some G) (clean : []∉G)
    (P : ℕ→Mat) (proj : ∀i,IsProjection (P i)) (C : ∀c∈G,ClauseLaw c P) :
    ∃q : ℕ→Mat,BoardModel (WiringSATTriples.board w) q := by
  let keys:=(source w).names.get
  have restored : (source w).formula.relabel keys=G := by
    dsimp only [keys];rw [packed parsed clean,SpectralRawFormula.restore]
  let laws : Compiler.Laws (source w).formula (P ∘ keys) := fun j=>
    Raw.pull keys _ P (C _ (restored ▸ List.mem_map.mpr ⟨_,List.getElem_mem j.isLt,rfl⟩))
  let vals:=Compiler.valuation (source w).formula (P ∘ keys) laws
  have typed := Compiler.valuation_model (source w).formula (P ∘ keys) laws (fun i=>proj (keys i))
  let e:=WiringSATTriples.numbering (source w).formula
  refine ⟨lookup e vals,lookup_projective _ _ typed.1,?_⟩
  intro t ht
  obtain ⟨u,mem,rfl⟩:=List.mem_map.mp ht
  change lookup e vals (e u.a).val+lookup e vals (e u.b).val+lookup e vals (e u.c).val=1
  simp only [lookup_at]
  exact typed.2 u mem

theorem negative {G : CNF ℕ} {w : Word} (parsed : HistoryCNF.parse w=some G)
    (complete : Uses Raw.named G) : ¬ HistoryCNF.BinarySAT w := by
  rintro ⟨H,found,a,yes⟩
  obtain rfl:=Option.some.inj (found.symm.trans parsed)
  exact Raw.not_sat ⟨Raw.named,Raw.parsed,a,eval_of_uses complete a yes⟩

def ProjectiveRing (w : Word) : Prop := ∃P : Fin (SingleRailSAT.stations w)→Mat,
    (∀i,IsProjection (P i)) ∧
      WiringNinePhase.Affine Mat (SharingCircle.rot _) (SingleRailSAT.program w) P

theorem projective_of_board {w : Word} {P : ℕ→Mat} (ok : BoardModel (WiringSATTriples.board w) P) :
    ProjectiveRing w := ⟨_,WiringProjective.ring_model _ _ ok⟩

theorem projective {G : CNF ℕ} {w : Word} (parsed : HistoryCNF.parse w=some G)
    (copies : Uses G Raw.named) : ProjectiveRing w := by
  have pro (i : ℕ) : IsProjection (Raw.numeric i) :=
    lookup_projective Raw.numbering projector (fun s=>⟨idempotent s,(hermitian s).eq⟩) i
  obtain ⟨P,ok⟩:=lift_laws parsed (nonempty copies) Raw.numeric pro (copiedLaw copies)
  exact projective_of_board ok

theorem separation {G : CNF ℕ} {w : Word} (parsed : HistoryCNF.parse w=some G)
    (copies : Uses G Raw.named) (complete : Uses Raw.named G) :
    ¬HistoryCNF.BinarySAT (SingleRailSAT.file w) ∧ ProjectiveRing w :=
  ⟨fun h=>negative parsed complete ((SingleRailSAT.file_iff w).mp h),projective parsed copies⟩

theorem samples {w : Word} (h : ProjectiveRing w) :
    ∃X : Fin (SingleRailSAT.stations w)→WiringProjective.Samples.Values,
      WiringNinePhase.Affine WiringProjective.Samples.Values (SharingCircle.rot _) (SingleRailSAT.program w) X ∧
        ∀i,WiringProjective.Samples.evaluator (WiringGroundQuadraticTest.defect (X i))=0 := by
  obtain ⟨P,proj,rows⟩:=h
  exact ⟨_,WiringProjective.Samples.rows _ _ P rows,fun i=>WiringProjective.Samples.defect_zero _ (proj i)⟩

theorem sos_limit {w : Word} (h : ProjectiveRing w) {k : ℕ}
    (sq : Fin k→Option (Fin (SingleRailSAT.stations w))→ℚ) (weight : Fin k→ℚ) (hw : ∀j,0≤weight j)
    (mul : Fin (SingleRailSAT.stations w)→Option (Fin (SingleRailSAT.stations w))→ℚ)
    (c : Fin (SingleRailSAT.stations w)→ℚ) :
    ¬∀v : Fin (SingleRailSAT.stations w)→ℚ, (-1:ℚ)=(∑j,weight j*(WiringProjective.Samples.affineForm (sq j) v)^2)
      +∑i,WiringProjective.Samples.affineForm (mul i) v*(v i+v (SharingCircle.rot _ i)+v (SingleRailSAT.program w i)-1)
      +∑i,c i*WiringGroundQuadraticTest.defect (v i) := by
  obtain ⟨P,proj,rows⟩:=h
  exact WiringProjective.Samples.no_degree_two _ _ P proj rows _ _ hw _ _

end PhysicalPnp.WiringContextual.Family
