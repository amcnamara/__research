import PhysicalPnp.WiringIncidenceBranches
import PhysicalPnp.WiringRectangularBase

/-! Moving one column or one row of the open grid reaches the next data rail
or the copy destination in the original clause/variable incidence graph. -/
namespace PhysicalPnp.WiringIncidence

open SharingCircle
open WiringRectangular (stride stride_val width height count)

def rowMajor {h w n : ℕ} (size : h*w=n) : Fin h × Fin w ≃ Fin n :=
  finProdFinEquiv.trans (finCongr size)

theorem address_val (size : h*w=n) (r : Fin h) (c : Fin w) :
    (rowMajor size (r,c)).val=c.val+w*r.val := rfl

theorem east (size : h*w=n) (r : Fin h) (c d : Fin w) (neighbor : c.val+1=d.val) :
    rot n (rowMajor size (r,c))=rowMajor size (r,d) := by
  apply Fin.ext
  have single := stride_val n 1 (rowMajor size (r,c))
  rw [show stride n 1=rot n by simp [stride]] at single
  rw [single,address_val]
  have step : c.val+w*r.val+1=(rowMajor size (r,d)).val := by rw [address_val]; omega
  rw [step,Nat.mod_eq_of_lt (rowMajor size (r,d)).isLt]

theorem south (size : h*w=n) (r s : Fin h) (c : Fin w) (neighbor : r.val+1=s.val) :
    stride n w (rowMajor size (r,c))=rowMajor size (s,c) := by
  apply Fin.ext
  rw [stride_val,address_val]
  have step : c.val+w*r.val+w=(rowMajor size (s,c)).val := by
    rw [address_val,←neighbor,Nat.mul_succ]; omega
  rw [step,Nat.mod_eq_of_lt (rowMajor size (s,c)).isLt]

def strideRectangle (size : h*w=n) : Rectangle (named (rot n) (stride n w)) h w :=
  rectangle _ _ (rowMajor size).toEmbedding (east size) (south size)

theorem positive_grid (j : ℕ) : ∃ F, HistoryCNF.parse (WiringRectangular.file j true)=some F ∧
    Nonempty (Rectangle F (height j) (width j)) :=
  ⟨_,parsed _ _,⟨strideRectangle (show height j*width j=count j from Nat.mul_comm ..)⟩⟩

theorem negative_grid (j : ℕ) : ∃ F, HistoryCNF.parse (WiringRectangular.file j false)=some F ∧
    Nonempty (Rectangle F (width j) (height j)) :=
  ⟨_,parsed _ _,⟨strideRectangle (show width j*height j=count j from rfl)⟩⟩

end PhysicalPnp.WiringIncidence
