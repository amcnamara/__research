import PhysicalPnp.LastSymbolMachine
import PhysicalPnp.IsingImprovementRadius

/-! The unpadded two-track compiler on the last-bit language. The certificate
bound is zero and the public deadline is the earliest possible halting time. -/
namespace PhysicalPnp.LastSymbolControl

open IsingTwoTrackVerifier (order energy)
open IsingImprovement (reference)

def input (b : Bool) (k : ℕ) : Word := List.replicate k false ++ [b]
@[simp] theorem input_length (b : Bool) (k : ℕ) : (input b k).length=k+1 := by simp [input]
@[simp] theorem input_answer (b : Bool) (k : ℕ) : language (input b k)=b := append_bit _ b

theorem total (x : Word) : Thermal.TotalAt verifier x 0 (x.length+1) := by
  intro w limit
  have none : w=[] := by simpa using limit
  exact ⟨language x,none ▸ halts x⟩

theorem accepts (x : Word) : Thermal.Accepts verifier x 0 (x.length+1) ↔ language x=true := by
  constructor
  · rintro ⟨w,limit,hit⟩
    have none : w=[] := by simpa using limit
    exact verifier.halt_unique _ (halts x) (none ▸ hit)
  · intro yes
    exact ⟨[],by simp,yes ▸ halts x⟩

def formula (x : Word) := ParsimoniousCNF.verifierCNF verifier x 0 (x.length+1)

theorem models (x : Word) :
    Fintype.card (ParsimoniousCNF.Models (formula x)) = if language x then 1 else 0 := by
  rw [formula,ParsimoniousCNF.model_count _ _ _ _ (total x),Fintype.card_subtype]
  have only (c : Thermal.Certificate 0) : Thermal.word c=[] := by simpa using Thermal.word_bound c
  have size := Thermal.certificate_count 0
  cases h : language x <;> simp [only,halts,h] at size ⊢

theorem improves_iff (x : Word) :
    (∃ s,energy (formula x) s<energy (formula x) (reference (formula x))) ↔ language x=true :=
  (SignedCut.improves_iff (IsingImprovement.graph (formula x)) (reference (formula x))).symm.trans
    ((IsingImprovement.cut_iff_accepts verifier x 0 _ (total x)).trans (accepts x))

/-- The time cost enters via each label of each spacetime cell of the explicit
history CNF. This inequality holds for every verifier and witness size. -/
theorem clock_order (V : Machine) (x : Word) (w t : ℕ) :
    2*HistoryCNF.siteCount V*(2*t+2)*(4*t+3)+4*w ≤ order (ParsimoniousCNF.verifierCNF V x w t) := by
  calc
    _ = 2*HistoryCNF.variableCount (HistoryCNF.siteCount V) w (t+t+1) := by unfold HistoryCNF.variableCount; ring
    _ ≤ _ := IsingImprovementRadius.arity_order _

theorem site_count : HistoryCNF.siteCount verifier=40 := rfl

theorem order_lower (x : Word) :
    80*(2*(x.length+1)+2)*(4*(x.length+1)+3) ≤ order (formula x) := by
  simpa only [site_count,Nat.reduceMul,Nat.mul_zero,Nat.add_zero] using clock_order verifier x 0 (x.length+1)

/-- Equal-length words share the same physical geometry on this control.
Only the data pinned into the verifier changes. -/
theorem same_order (x y : Word) (len : x.length=y.length) : order (formula x)=order (formula y) := by
  have identical (t : ℕ) :
      order (ParsimoniousCNF.verifierCNF verifier x 0 t)=order (ParsimoniousCNF.verifierCNF verifier y 0 t) := by
    let F := ParsimoniousCNF.verifierCNF verifier x 0 t
    let G := ParsimoniousCNF.verifierCNF verifier y 0 t
    have shape : F.map List.length=G.map List.length := FirstSymbolControl.verifier_shape verifier x y len 0 t
    have clauses := congrArg List.length shape
    simp only [List.length_map] at clauses
    have occurrences : LocalReferenceSpin.literalCount F=LocalReferenceSpin.literalCount G := congrArg List.sum shape
    have rows : PlanarVerifierReadout.rows F=PlanarVerifierReadout.rows G := by
      simp only [PlanarVerifierReadout.rows,LocalReferenceSpin.spin_count,clauses,occurrences]
    have cols : PlanarVerifierReadout.columns F=PlanarVerifierReadout.columns G := by
      simp only [PlanarVerifierReadout.columns,LocalReferenceSpin.factor_count,clauses,occurrences]
    change order F=order G
    simp only [IsingTwoTrackVerifier.order,IsingSelectorRecords.n,IsingSelectorRecords.m,IsingSelectorRecords.oldCount,
      PlanarVerifierReadout.cells,rows,cols]
  have shift := congrArg (fun t : ℕ => order (ParsimoniousCNF.verifierCNF verifier x 0 t))
    (congrArg (fun n : ℕ => n+1) len)
  exact shift.trans (identical (y.length+1))

end PhysicalPnp.LastSymbolControl
