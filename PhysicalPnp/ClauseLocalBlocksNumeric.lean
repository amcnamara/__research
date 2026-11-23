import PhysicalPnp.ClauseLocalBlocksPresentation

/-! Transfer the affine promise through arbitrary sparse natural names
and through the actual dense coordinate assignment returned by the parser.
An injection may leave unused coordinates in its codomain. -/
namespace PhysicalPnp.ClauseLocalBlocks
open Std.Sat (CNF)
open LocalReferenceSpin (Formula)

def SmallNames [DecidableEq α] (F : CNF α) := ∀ c∈F,(scope c).card≤3
def AffineNames [DecidableEq α] (F : CNF α) := ∀ (s : Finset α) (x y z : α→Bool),
  (fiber F s).eval x=true → (fiber F s).eval y=true → (fiber F s).eval z=true →
    (fiber F s).eval (fun v=>x v ^^ y v ^^ z v)=true

theorem small_rename [DecidableEq α] [DecidableEq β] (e : α ↪ β) (F : CNF α) :
    SmallNames (F.relabel e) ↔ SmallNames F := by
  constructor
  · intro h c hc
    have a := h (c.relabel e) (List.mem_map.mpr ⟨c,hc,rfl⟩)
    simpa only [scope_relabel,Finset.card_map] using a
  · intro h c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    simpa only [scope_relabel,Finset.card_map] using h d hd

private theorem fresh_fiber [DecidableEq α] [DecidableEq β] (e : α ↪ β) (F : CNF α) (s : Finset β)
    (none : ¬∃c∈F,(scope c).map e=s) : fiber (F.relabel e) s=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  simp [scope_relabel,show ¬(scope d).map e=s from fun eq=>none ⟨d,hd,eq⟩]

private theorem mapped_eval [DecidableEq α] [DecidableEq β] (e : α ↪ β) (F : CNF α) (s : Finset α)
    (x : β→Bool) : (fiber (F.relabel e) (s.map e)).eval x=(fiber F s).eval (x∘e) :=
  (congrArg (CNF.eval x) (fiber_relabel e F s)).trans (CNF.eval_relabel e x _)

theorem affine_rename [DecidableEq α] [DecidableEq β] (e : α ↪ β) (F : CNF α) :
    AffineNames (F.relabel e) ↔ AffineNames F := by
  classical
  constructor
  · intro all s x y z hx hy hz
    let lift (w : α→Bool) := Function.extend e w (fun _=>false)
    have back (w : α→Bool) : lift w∘e=w := Function.extend_comp e.injective _ _
    have agree (w : α→Bool) : (fiber (F.relabel e) (s.map e)).eval (lift w)=(fiber F s).eval w := by
      rw [mapped_eval,back]
    have h := all (s.map e) (lift x) (lift y) (lift z) ((agree x).trans hx) ((agree y).trans hy) ((agree z).trans hz)
    rw [mapped_eval] at h
    have restriction : (fun v=>lift x v ^^ lift y v ^^ lift z v)∘e=(fun v=>x v ^^ y v ^^ z v) := by
      funext i
      change (lift x (e i) ^^ lift y (e i) ^^ lift z (e i))=_
      rw [show lift x (e i)=x i from congrFun (back x) i,
        show lift y (e i)=y i from congrFun (back y) i,show lift z (e i)=z i from congrFun (back z) i]
    rwa [restriction] at h
  · intro all t x y z hx hy hz
    by_cases found : ∃c∈F,(scope c).map e=t
    · obtain ⟨c,_,rfl⟩ := found
      simp only [mapped_eval] at hx hy hz ⊢
      exact all _ _ _ _ hx hy hz
    · rw [fresh_fiber e F t found]
      rfl

def packedNames (F : CNF ℕ) : Fin (SpectralRawFormula.pack F).names.length ↪ ℕ :=
  ⟨(SpectralRawFormula.pack F).names.get,List.nodup_iff_injective_get.mp (List.nodup_dedup _)⟩

theorem packed_promises (F : CNF ℕ) :
    (Narrow (SpectralRawFormula.pack F).formula ↔ SmallNames F) ∧
    (ByScopeAffine (SpectralRawFormula.pack F).formula ↔ AffineNames F) := by
  have recover : (SpectralRawFormula.pack F).formula.relabel (packedNames F)=F := SpectralRawFormula.restore F
  have s := (small_rename (packedNames F) (SpectralRawFormula.pack F).formula).symm
  have a := (affine_rename (packedNames F) (SpectralRawFormula.pack F).formula).symm
  rw [recover] at s a
  exact ⟨s,a⟩

theorem packed_presentation (e : Fin n ≃ Fin m) (F : Formula n) (G : Formula m) (p : Presentation e F G)
    (f : Fin m ↪ ℕ) (small : Narrow F) (affine : ByScopeAffine F) :
    Narrow (SpectralRawFormula.pack (G.relabel f)).formula ∧
    ByScopeAffine (SpectralRawFormula.pack (G.relabel f)).formula := by
  have preserved := presented e F G p small affine
  have packed := packed_promises (G.relabel f)
  exact ⟨packed.1.mpr ((small_rename f G).mpr preserved.1),
    packed.2.mpr ((affine_rename f G).mpr preserved.2.1)⟩

end PhysicalPnp.ClauseLocalBlocks
