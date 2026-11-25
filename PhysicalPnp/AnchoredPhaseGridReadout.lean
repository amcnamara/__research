import PhysicalPnp.AnchoredPhaseReaderGrid
import PhysicalPnp.AnchoredPhaseGridPins
import PhysicalPnp.BinarySATMembership

/-! The general phase reader discovers its split variable from the ordinary
binary file. Its verdict and original-file witness persist under arbitrary
row and literal permutations and injective numerical renamings. -/

namespace PhysicalPnp.AnchoredPhaseGrid.Readout

open Std.Sat (CNF)
open AnchoredPhaseReader (Result read raw Gated Models)
open GridWitnessOrder (Site Adj)

/-- The file may use any digit spelling parsed as the indicated rows. Each
row may independently permute its literals after the global row permutation. -/
def Spells (F : CNF α) (name : α→ℕ) (w : Word) : Prop :=
  ∃ G H : CNF ℕ, HistoryCNF.parse w=some G ∧ (F.relabel name).Perm H ∧ List.Forall₂ List.Perm H G

private theorem all_rows {F H G : List (List α)} (rows : F.Perm H) (lits : List.Forall₂ List.Perm H G)
    (P : List α→Prop) (respect : ∀c d,c.Perm d → (P c ↔ P d)) :
    (∀c∈F,P c) ↔ ∀c∈G,P c := by
  have outer : (∀c∈F,P c) ↔ ∀c∈H,P c :=
    ⟨fun a c hc=>a c (rows.mem_iff.mpr hc),fun a c hc=>a c (rows.mem_iff.mp hc)⟩
  apply outer.trans
  clear outer rows
  induction lits with
  | nil => rfl
  | cons perm _ ih =>
    simp only [List.forall_mem_cons]
    exact and_congr (respect _ _ perm) ih

private theorem gated_reorder {F H G : CNF α} (u : α) (rows : F.Perm H) (lits : List.Forall₂ List.Perm H G)
    (gate : Gated F u) : Gated G u := by
  apply (all_rows rows lits (fun c=>c.length≠1 → ∃s,(u,s)∈c ∧ ∀l∈c,l.2=s) ?_).mp gate
  intro c d perm
  simp only [perm.length_eq,perm.mem_iff]

private theorem same_eval {F H G : CNF α} (rows : F.Perm H) (lits : List.Forall₂ List.Perm H G)
    (a : α→Bool) : F.eval a=true ↔ G.eval a=true := by
  rw [AnchoredPhaseReader.eval_iff,AnchoredPhaseReader.eval_iff]
  apply all_rows rows lits
  intro c d perm
  simp only [perm.mem_iff]

/-- Decode the accepting names into the full occurrence mask of this very
file. Both a refutation and an undecided input have no positive mask. -/
def mask (w : Word) : Option Word :=
  match raw w with
  | .yes ns => some (VerifierMaskRigidity.fullMask w (AnchoredPhaseReader.assignment ns))
  | _ => none

theorem mask_sound (w c : Word) (emits : mask w=some c) : BinarySATVerifier.accepts w c=true := by
  cases h : raw w with
  | unknown => simp [mask,h] at emits
  | no => simp [mask,h] at emits
  | yes ns =>
    obtain rfl := Option.some.inj (by simpa only [mask,h] using emits)
    obtain ⟨F,p,yes⟩ := AnchoredPhaseReader.raw_witness w ns h
    exact VerifierMaskRigidity.fullMask_accepts _ _ p _ yes

/-- The emitted mask fits the original native verifier's certificate track
and makes that single-head verifier accept by its proved deadline. -/
theorem mask_native (w c : Word) (emits : mask w=some c) : c.length=w.length ∧
    (BinarySATMembership.verifier.run (BinarySATMembership.verifier.initial w c)
      (BinarySATMembership.clock.eval w.length)).control=.halt true := by
  have accepted := mask_sound w c emits
  have size := ((BinarySATMembership.accepts_iff w c).mp accepted).1
  exact ⟨size,(BinarySATMembership.verifies w c size.le).trans (congrArg Control.halt accepted)⟩

/-- Both outcomes refer to the actual reader. A positive run emits a mask
accepted by the certificate verifier. A negative run reaches its no result. -/
structure Certified (w : Word) (b : Bool) : Prop where
  decision : read w=some b
  positive : b=true → ∃c,mask w=some c ∧ BinarySATVerifier.accepts w c=true
  negative : b=false → raw w=.no

theorem Certified.sat_iff {w : Word} {b : Bool} (result : Certified w b) :
    HistoryCNF.BinarySAT w ↔ b=true := AnchoredPhaseReader.read_sound w b result.decision

theorem certified (w : Word) (b : Bool) (decision : read w=some b) : Certified w b := by
  refine ⟨decision,?_,?_⟩
  · rintro rfl
    cases eq : raw w with
    | unknown => simp [AnchoredPhaseReader.read,eq,Result.bit] at decision
    | no => simp [AnchoredPhaseReader.read,eq,Result.bit] at decision
    | yes ns =>
      have emits : mask w=some (VerifierMaskRigidity.fullMask w (AnchoredPhaseReader.assignment ns)) := by
        simp [mask,eq]
      exact ⟨_,emits,mask_sound _ _ emits⟩
  · rintro rfl
    cases eq : raw w <;> simp_all [AnchoredPhaseReader.read,Result.bit]

/-- Transport the exact source verdict through renaming and reordering.
Extending an assignment off the named variables is used only in the proof.
The executing search is the same for every file and receives no naming map. -/
theorem of_spelling (F : CNF α) (u : α) (gate : Gated F u) (name : α ↪ ℕ)
    (w : Word) (spells : Spells F name w) (b : Bool) (verdict : Models F ↔ b=true) : Certified w b := by
  obtain ⟨G,H,parsed,rows,lits⟩ := spells
  have known := AnchoredPhaseReader.raw_gated w G (name u) parsed
    (gated_reorder _ rows lits (AnchoredPhaseReader.gated_relabel _ _ name gate))
  have same : HistoryCNF.BinarySAT w ↔ Models F := by
    constructor
    · rintro ⟨D,dec,a,good⟩
      obtain rfl := Option.some.inj (dec.symm.trans parsed)
      exact ⟨a∘name,(CNF.eval_relabel ..).symm.trans ((same_eval rows lits a).mpr good)⟩
    · rintro ⟨a,good⟩
      let x := Function.extend name a (fun _=>false)
      have back : x ∘ name=a := funext (name.injective.extend_apply a (fun _=>false))
      exact ⟨G,parsed,x,(same_eval rows lits x).mp ((CNF.eval_relabel ..).trans (back ▸ good))⟩
  have bit : HistoryCNF.binarySATLanguage w=b :=
    Bool.eq_iff_iff.mpr ((HistoryCNF.binarySATLanguage_correct w).trans (same.trans verdict))
  exact certified w b (known.trans (congrArg some bit))

theorem unpinned (m : ℕ) (name : Var m ↪ ℕ) (w : Word) (h : Spells (formula m) name w) :
    Certified w true := by
  apply of_spelling (formula m) (phase m) (AnchoredPhaseReader.grid_gated m) name w h
  exact ⟨fun _=>rfl,fun _=>(HistoryCNF.serialize_sat_iff _).mp (file_yes m)⟩

private theorem attach_gated (a b c d : Site m) :
    Gated (Pins.attach a b c d (formula m)) (phase m) :=
  AnchoredPhaseReader.gated_units _ _
    [(site a,false),(site b,false),(site c,true),(site d,true)] (AnchoredPhaseReader.grid_gated m)

/-- Pinning adjacent sites false fixes the phase. The two occupied sites
must avoid both pins and each other's grid neighbors. -/
theorem pinned (a b c d : Site m) (edge : Adj a b) (name : Var m ↪ ℕ) (w : Word)
    (h : Spells (Pins.attach a b c d (formula m)) name w) :
    Certified w (decide (a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ ¬Adj c d)) := by
  apply of_spelling _ (phase m) (attach_gated a b c d) name w h
  simpa only [decide_eq_true_eq] using (HistoryCNF.serialize_sat_iff _).symm.trans (Pins.sat a b c d edge)

open private point from PhysicalPnp.AnchoredPhaseGridPins

def matchedFormula (k : ℕ) (b : Bool) : CNF (Var (k+3)) :=
  Pins.attach (point k 1 0) (point k 1 1) (point k 0 0) (point k 0 (if b then 2 else 1)) (formula (k+3))

theorem matched (k : ℕ) (b : Bool) (name : Var (k+3) ↪ ℕ) (w : Word)
    (h : Spells (matchedFormula k b) name w) : Certified w b :=
  of_spelling (matchedFormula k b) (phase (k+3)) (attach_gated _ _ _ _) name w h b
    ((HistoryCNF.serialize_sat_iff _).symm.trans (Pins.matched_sat k b))

private def natural (n : ℕ) : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩

theorem original (F : CNF (Fin n)) : Spells F Fin.val (HistoryCNF.serialize F) :=
  ⟨_,_,HistoryCNF.parse_serialize F,List.Perm.refl _,List.forall₂_same.mpr fun c _=>List.Perm.refl c⟩

theorem file_certified (m : ℕ) : Certified (file m) true :=
  unpinned m (natural _) _ (original _)

theorem matched_certified (k : ℕ) (b : Bool) : Certified (Pins.matched k b) b :=
  matched k b (natural _) _ (original _)

/-- A concrete scrambled file reverses the row order and reverses the
literal order separately in each row after renaming its sites. -/
def scramble (name : α→Fin d) (F : CNF α) : Word :=
  HistoryCNF.serialize (((F.relabel name).reverse).map List.reverse)

theorem scrambled (name : α→Fin d) (F : CNF α) :
    Spells F (Fin.val ∘ name) (scramble name F) := by
  let H := (F.relabel (Fin.val ∘ name)).reverse
  have computed : (CNF.relabel Fin.val (((F.relabel name).reverse).map List.reverse)) = H.map List.reverse := by
    simp [H,CNF.relabel,CNF.Clause.relabel,List.map_map,Function.comp_def]
  refine ⟨_,H,HistoryCNF.parse_serialize _,(List.reverse_perm _).symm,?_⟩
  rw [computed]
  apply List.forall₂_map_right_iff.mpr
  exact List.forall₂_same.mpr fun _ _=>(List.reverse_perm _).symm

theorem scrambled_unpinned (m : ℕ) (name : Var m ↪ Fin d) :
    Certified (scramble name (formula m)) true :=
  unpinned m (name.trans (natural _)) _ (scrambled name _)

theorem scrambled_matched (k : ℕ) (b : Bool) (name : Var (k+3) ↪ Fin d) :
    Certified (scramble name (matchedFormula k b)) b :=
  matched k b (name.trans (natural _)) _ (scrambled name _)

end PhysicalPnp.AnchoredPhaseGrid.Readout
