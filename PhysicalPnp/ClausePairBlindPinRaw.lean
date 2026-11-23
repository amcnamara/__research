import PhysicalPnp.ClausePairBlindPin
import PhysicalPnp.ClauseLocalBlocksNumeric

/-! Transport one proper ternary clause per scope through the public binary
syntax. The name injection can leave unused indices or use arbitrarily long
numeric names. Any binary spellings accepted by the parser are covered. -/
namespace PhysicalPnp.ClausePairBlindPin
open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseLocalBlocks (scope scope_relabel Presentation packedNames)
open SpectralRawFormula (Packed pack)
open private inner outer_eval from PhysicalPnp.ClauseLocalBlocksPresentation

private theorem literal_names (e : α ↪ β) (c : CNF.Clause α) :
    (c.relabel e).map Prod.fst=(c.map Prod.fst).map e := by
  simp [CNF.Clause.relabel,List.map_map,Function.comp_def]

private theorem scopes_map [DecidableEq α] [DecidableEq β] (e : α ↪ β) (F : CNF α) :
    (F.relabel e).map scope=(F.map scope).map (Finset.map e) := by
  induction F with
  | nil => rfl
  | cons c F ih => simp [scope_relabel,ih]

theorem shape_relabel [DecidableEq α] [DecidableEq β] (e : α ↪ β) (F : CNF α) :
    Shape (F.relabel e) ↔ Shape F := by
  have dims (c : CNF.Clause α) : (c.relabel e).length=c.length := List.length_map ..
  have nodup (c : CNF.Clause α) : ((c.relabel e).map Prod.fst).Nodup ↔ (c.map Prod.fst).Nodup := by
    rw [literal_names]
    exact List.nodup_map_iff e.injective
  constructor
  · rintro ⟨distinct,proper⟩
    rw [scopes_map,List.nodup_map_iff (Finset.map_injective e)] at distinct
    refine ⟨distinct,fun c hc=>?_⟩
    obtain ⟨names,len⟩ := proper (c.relabel e) (List.mem_map.mpr ⟨_,hc,rfl⟩)
    exact ⟨(nodup c).mp names,(dims c).symm.trans len⟩
  · rintro ⟨distinct,proper⟩
    refine ⟨?_,?_⟩
    · rw [scopes_map,List.nodup_map_iff (Finset.map_injective e)]
      exact distinct
    · intro d hd
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
      exact ⟨(nodup c).mpr (proper c hc).1,(dims c).trans (proper c hc).2⟩

theorem shape_outer [DecidableEq α] {F G : CNF α} (h : F.Perm G) : Shape F ↔ Shape G :=
  ⟨fun ⟨d,p⟩=>⟨(h.map scope).nodup_iff.mp d,fun c hc=>p c (h.mem_iff.mpr hc)⟩,
   fun ⟨d,p⟩=>⟨(h.map scope).nodup_iff.mpr d,fun c hc=>p c (h.mem_iff.mp hc)⟩⟩

private theorem scope_perm [DecidableEq α] {c d : CNF.Clause α} (p : c.Perm d) : scope c=scope d := by
  ext i
  exact List.mem_toFinset.trans ((p.map Prod.fst).mem_iff.trans List.mem_toFinset.symm)

private theorem scopes_perm [DecidableEq α] {F G : CNF α} (h : List.Forall₂ List.Perm F G) :
    F.map scope=G.map scope := by
  induction h with
  | nil => rfl
  | cons p _ ih => simp [scope_perm p,ih]

theorem shape_inner [DecidableEq α] {F G : CNF α} (h : List.Forall₂ List.Perm F G) : Shape F ↔ Shape G := by
  have all : (∀c∈F,(c.map Prod.fst).Nodup ∧ c.length=3) ↔ ∀c∈G,(c.map Prod.fst).Nodup ∧ c.length=3 := by
    induction h with
    | nil => rfl
    | cons p _ ih =>
      simp only [List.forall_mem_cons,(p.map Prod.fst).nodup_iff,p.length_eq,ih]
  unfold Shape
  rw [scopes_perm h,all]

theorem shape_presented (e : Fin n ≃ Fin m) (F : Formula n) (G : Formula m) (p : Presentation e F G) :
    Shape G ↔ Shape F := by
  obtain ⟨H,outer,inner⟩ := p
  exact (shape_inner inner).symm.trans ((shape_outer outer).symm.trans (shape_relabel e.toEmbedding F))

theorem presented_eval (e : Fin n ≃ Fin m) (F : Formula n) (G : Formula m) (p : Presentation e F G)
    (a : Fin m→Bool) : G.eval a=F.eval (a∘e) := by
  obtain ⟨H,h,k⟩ := p
  exact ((inner k).2.1 a).symm.trans ((outer_eval h a).symm.trans (CNF.eval_relabel e a F))

theorem packed_shape (F : CNF ℕ) : Shape (pack F).formula ↔ Shape F := by
  have restored : (pack F).formula.relabel (packedNames F)=F := SpectralRawFormula.restore F
  have h := (shape_relabel (packedNames F) (pack F).formula).symm
  rw [restored] at h
  exact h

theorem raw_shape (F : CNF ℕ) (w : Word) (p : Packed) (spelling : HistoryCNF.parse w=some F)
    (parsed : SpectralRawFormula.parse w=some p) : Shape p.formula ↔ Shape F := by
  have same : p=pack F := by simpa [SpectralRawFormula.parse,spelling] using parsed.symm
  exact same ▸ packed_shape F

theorem packed_zero (F : CNF ℕ) : (pack F).formula.eval (fun _=>false)=F.eval (fun _=>false) := by
  have h := CNF.eval_relabel (pack F).names.get (fun _=>false) (pack F).formula
  rw [SpectralRawFormula.restore] at h
  exact h.symm

theorem raw_zero (F : CNF ℕ) (w : Word) (p : Packed) (spelling : HistoryCNF.parse w=some F)
    (parsed : SpectralRawFormula.parse w=some p) : p.formula.eval (fun _=>false)=F.eval (fun _=>false) := by
  have same : p=pack F := by simpa [SpectralRawFormula.parse,spelling] using parsed.symm
  exact same ▸ packed_zero F

theorem raw_presented (e : Fin n ≃ Fin m) (F : Formula n) (G : Formula m) (presentation : Presentation e F G)
    (f : Fin m ↪ ℕ) (w : Word) (spelling : HistoryCNF.parse w=some (G.relabel f)) :
    ∃p : Packed,SpectralRawFormula.parse w=some p ∧ (Shape p.formula ↔ Shape F) := by
  refine ⟨pack (G.relabel f),?_,(packed_shape _).trans ((shape_relabel f G).trans (shape_presented e F G presentation))⟩
  simp [SpectralRawFormula.parse,spelling]

end PhysicalPnp.ClausePairBlindPin
