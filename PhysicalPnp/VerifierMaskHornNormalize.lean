import PhysicalPnp.VerifierMaskHornPaddingFailure

/-! Remove syntactic tautologies across the entire parsed formula, run the
bounded Horn selector on its remaining dense coordinates, then re-evaluate
all physical occurrence slots and check the resulting original raw mask. -/
namespace PhysicalPnp.VerifierMaskHornNormalize
open Std.Sat

/-- Compare the numeric name and the opposite sign, regardless of spelling,
order, or extra repeated occurrences. -/
def tautological [DecidableEq α] (c : CNF.Clause α) : Bool :=
  c.any (fun l=>decide ((l.1,!l.2)∈c))

def clean [DecidableEq α] (F : CNF α) : CNF α := F.filter (fun c=> !tautological c)

theorem tautological_spec [DecidableEq α] (c : CNF.Clause α) :
    tautological c=true ↔ ∃l∈c,(l.1,!l.2)∈c := by simp [tautological]

theorem tautological_eval [DecidableEq α] (c : CNF.Clause α) (v : α→Bool) (t : tautological c=true) :
    c.eval v=true := by
  obtain ⟨⟨i,b⟩,hl,ho⟩:=(tautological_spec c).1 t
  cases b <;> cases val : v i
  · exact List.any_eq_true.mpr ⟨_,hl,by simp [val]⟩
  · exact List.any_eq_true.mpr ⟨_,ho,by simp [val]⟩
  · exact List.any_eq_true.mpr ⟨_,ho,by simp [val]⟩
  · exact List.any_eq_true.mpr ⟨_,hl,by simp [val]⟩

theorem clean_eval [DecidableEq α] (F : CNF α) (v : α→Bool) : (clean F).eval v=F.eval v := by
  induction F with
  | nil=>rfl
  | cons c cs ih=>
    cases t : tautological c <;> simp [clean,t,CNF.eval_cons] at ih ⊢
    · exact congrArg (c.eval v && ·) ih
    · simp [tautological_eval _ v t,ih]

theorem clean_append [DecidableEq α] (F G : CNF α) : clean (F++G)=clean F++clean G := List.filter_append ..

@[simp] theorem clean_rows (r : ℕ) : clean (VerifierMaskHornPadding.rows r)=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro c member
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp member
  simp [tautological,VerifierMaskHornPadding.block]

/-- Use only the surviving names when choosing a setting. All other names
receive the ordinary false default of the dense-to-numeric extension. -/
private def fromClean (k : ℕ) (G : CNF ℕ) : Option (ℕ→Bool) :=
  let p:=SpectralRawFormula.pack G
  (VerifierMaskHornSelect.dense p.formula k).map (fun v=>SpectralRawFormula.extend p v.get)

def candidate (k : ℕ) (F : CNF ℕ) := fromClean k (clean F)

theorem candidate_sound (k : ℕ) (F : CNF ℕ) (a : ℕ→Bool) (found : candidate k F=some a) :
    F.eval a=true := by
  obtain ⟨v,h,rfl⟩:=Option.map_eq_some_iff.mp found
  let p:=SpectralRawFormula.pack (clean F)
  have yes:=VerifierMaskHornSelect.dense_sound p.formula k v h
  let a:=SpectralRawFormula.extend p v.get
  have inverse : a ∘ p.names.get=v.get := SpectralRawFormula.restrict_extend (clean F) v.get
  have restored:=SpectralRawFormula.restore (clean F)
  rw [←clean_eval F]
  change (clean F).eval a=true
  rw [←restored,CNF.eval_relabel,inverse]
  exact yes

def recover (k : ℕ) (x : Word) : Option Word := do
  let F ← HistoryCNF.parse x
  let a ← candidate k F
  let w:=VerifierMaskRigidity.fullMask x a
  if BinarySATVerifier.accepts x w then return w else none

theorem sound (k : ℕ) (x w : Word) (found : recover k x=some w) : BinarySATVerifier.accepts x w=true := by
  cases p : HistoryCNF.parse x with
  | none=>simp [recover,p] at found
  | some F=>
    cases h : candidate k F with
    | none=>simp [recover,p,h] at found
    | some a=>
      have yes:=VerifierMaskRigidity.fullMask_accepts x F p a (candidate_sound k F a h)
      simp [recover,p,h,yes] at found
      exact found ▸ yes

theorem successful (k : ℕ) (x : Word) :
    (recover k x).isSome=((HistoryCNF.parse x).bind (candidate k)).isSome := by
  cases p : HistoryCNF.parse x with
  | none=>simp [p,recover]
  | some F=>
    cases h : candidate k F with
    | none=>simp [p,recover,h]
    | some a=>simp [p,recover,h,VerifierMaskRigidity.fullMask_accepts x F p a (candidate_sound k F a h)]

theorem on_parse (k : ℕ) (x : Word) (F : CNF ℕ) (parsed : HistoryCNF.parse x=some F) :
    let p:=SpectralRawFormula.pack (clean F)
    (recover k x).isSome=true ↔ (∃a,F.eval a=true) ∧
      ∃ C, VerifierMaskHornGraph.Covers (VerifierMaskHornGraph.edges p.formula) C ∧ C.card≤p.names.length+k := by
  rw [successful,parsed]
  change ((VerifierMaskHornSelect.dense (SpectralRawFormula.pack (clean F)).formula k).map _).isSome=true ↔ _
  have some_map {α β : Type} (opt : Option α) (f : α→β) : (opt.map f).isSome=opt.isSome := by cases opt <;> rfl
  rw [some_map,VerifierMaskHornSelect.dense_iff,←SpectralRawFormula.sat_iff]
  simp_rw [clean_eval]

theorem pad_invariant (r k : ℕ) (x : Word) :
    (recover k (VerifierMaskHornPadding.pad r x)).isSome=(recover k x).isSome := by
  rw [successful,successful,VerifierMaskHornPadding.parse_pad]
  cases h : HistoryCNF.parse x with
  | none=>rfl
  | some F=>
    change (fromClean k (clean (VerifierMaskHornPadding.rows r++F))).isSome=_
    rw [clean_append,clean_rows,List.nil_append]
    rfl

/-- On an already cleaned file even the returned original occurrence mask
is the same as in the prior public selector. -/
theorem unchanged (k : ℕ) (x : Word) (F : CNF ℕ) (parsed : HistoryCNF.parse x=some F)
    (already : clean F=F) : recover k x=VerifierMaskHornSelect.recover k x := by
  let p:=SpectralRawFormula.pack F
  have pp : SpectralRawFormula.parse x=some p := by simp [SpectralRawFormula.parse,parsed,p]
  have asF : candidate k F=(VerifierMaskHornSelect.dense p.formula k).map
      (fun b=>SpectralRawFormula.extend p b.get) := by rw [candidate,already]; rfl
  cases chosen : VerifierMaskHornSelect.dense p.formula k with
  | none=>
    have data : candidate k F=none := by rw [asF,chosen]; rfl
    simp [recover,VerifierMaskHornSelect.recover,parsed,pp,data,chosen]
  | some v=>
    have data : candidate k F=some (SpectralRawFormula.extend p v.get) := by rw [asF,chosen]; rfl
    have ok:=VerifierMaskRigidity.fullMask_accepts x F parsed _ (candidate_sound k F _ data)
    simp [recover,VerifierMaskHornSelect.recover,parsed,pp,data,ok,chosen]

theorem empty_success (r k : ℕ) : (recover k (VerifierMaskHornPadding.pad r [false])).isSome=true := by
  rw [pad_invariant]
  have parsed : HistoryCNF.parse [false]=some [] := rfl
  apply (on_parse k _ _ parsed).2
  refine ⟨⟨fun _=>false,rfl⟩,∅,?_,by simp⟩
  intro e _
  exact Fin.elim0 e.1.1

end PhysicalPnp.VerifierMaskHornNormalize
