import PhysicalPnp.WiringRectangular
import PhysicalPnp.SharingCircleNative

/-! The fixed one-head scanner checks the periodic assignment directly on
the numbered binary file. The class obstruction makes that test complete
on both rectangular controls. It uses the original, unpermuted addresses. -/
namespace PhysicalPnp.WiringRectangular

open SharingCircle

theorem periodic_model_of_moves (e σ : Order n) (he : Respects 1 e) (hs : Respects 2 σ) :
    Reduced e σ periodic := by
  have atSite (i : Fin n) : decide (residue i=0)=periodic i := by
    simp [residue,periodic,Fin.ext_iff,Fin.val_natCast]
  simpa only [atSite] using class_model residue e σ ((respects_iff 1 e).mp he) ((respects_iff 2 σ).mp hs)

theorem read_positive (e σ : Order n) (he : Respects 1 e) (hs : Respects 2 σ) :
    Reader.read (word e σ)=true := by
  rw [Reader.checked,eval_iff]
  exact checks_lift _ (periodic_model_of_moves e σ he hs)

theorem read_negative (e σ : Order n) (he : Respects 1 e) (hs : Respects 0 σ) (short : ¬9∣n) :
    Reader.read (word e σ)=false :=
  Bool.eq_false_iff.mpr (fun h=>negative e σ he hs short (Reader.sound_on_wiring e σ h))

theorem read_file (j : ℕ) (b : Bool) : Reader.read (file j b)=b := by
  have he := respects_rot (count j) (count_three j)
  cases b
  · exact read_negative _ _ he (respects_stride (count j) (height j) 0 (count_three j) (by dsimp [height];omega))
      (count_not_nine j)
  · exact read_positive _ _ he (respects_stride (count j) (width j) 2 (count_three j) (by dsimp [width];omega))

/-- One ordinary single-head machine decides both families in a single
left-to-right pass with one final transition. -/
theorem native : ∃ M : Machine,∀ (j : ℕ) (b : Bool), let x:=file j b
    (M.run (M.initial x []) (x.length+1)).control=.halt b := by
  obtain ⟨M,clock⟩:=Reader.native
  exact ⟨M,fun j b=>(clock (file j b)).trans (congrArg _ (read_file j b))⟩

end PhysicalPnp.WiringRectangular
