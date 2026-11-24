import PhysicalPnp.HistoryWriterLogicalCorrect

/-! A nonlinear class in which one boundary condition exactly decides the
existential history. The finite cell states carry a preorder, and loading,
updates and the accepting observation preserve the relevant inequalities. -/
namespace PhysicalPnp.HistoryBoundaryMonotone

open HistoryCNF (witness active)
open private Source Source.fixed Source.cert represent_word source mark source_layout from PhysicalPnp.HistoryCNF

structure Increasing (D : LocalDevice) [Preorder D.State] : Prop where
  pins : ∀ o, D.load o .blank ≤ D.load o (.bit true) ∧ D.load o (.bit false) ≤ D.load o (.bit true)
  tick : ∀ {a b c x y z}, a≤x → b≤y → c≤z → D.tick a b c ≤ D.tick x y z
  accept : ∀ {a b}, a≤b → D.read a = true → D.read b = true

theorem ordered_load (D : LocalDevice) [Preorder D.State] (inc : Increasing D) (x z : Word) (w : ℕ)
    (short : z.length≤w) (i : ℤ) :
    Verification.loadPair D x z i ≤ Verification.loadPair D x (List.replicate w true) i := by
  obtain ⟨len,data,rfl⟩ := represent_word z short
  let ones : Fin w → Bool := fun _ => true
  have full : witness (Fin.last w) ones = List.replicate w true := by simp [witness,ones]
  simp only [Verification.loadPair,←full,←source_layout]
  cases source x w i with
  | fixed m => exact le_rfl
  | cert j =>
    have present : active (Fin.last w) j = true := by simp [active,j.isLt]
    simp only [mark,present,if_true,ones]
    split
    · cases data j
      · exact (inc.pins _).2
      · exact le_rfl
    · exact (inc.pins _).1

theorem ordered_evolution (D : LocalDevice) [Preorder D.State] (inc : Increasing D)
    (u v : ℤ → D.State) (ordered : ∀ i,u i≤v i) (d : ℕ) (i : ℤ) :
    evolve D.tick u d i ≤ evolve D.tick v d i := by
  induction d generalizing i with
  | zero => exact ordered i
  | succ d ih => exact inc.tick (ih (i-1)) (ih i) (ih (i+1))

/-- The all-ones word has maximum legal length. It realizes all YES
histories under the monotonicity hypotheses. -/
theorem top_file (D : LocalDevice) [Preorder D.State] (inc : Increasing D) (e : D.State ≃ Fin k)
    (x : Word) (w d z : ℕ) (wide : d=x.length+w+z) :
    HistoryCNF.binarySATLanguage (HistoryWriter.Logical.file D e x w d z) =
      D.read (evolve D.tick (Verification.loadPair D x (List.replicate w true)) d 0) := by
  apply Bool.eq_iff_iff.mpr
  rw [HistoryCNF.binarySATLanguage_correct,HistoryWriter.Logical.sat_iff _ _ _ _ _ _ wide,HistoryCNF.encode_sat_iff]
  constructor
  · rintro ⟨v,short,yes⟩
    exact inc.accept (ordered_evolution D inc _ _ (ordered_load D inc x v w short) d 0) yes
  · intro yes
    exact ⟨List.replicate w true,by simp,yes⟩

def evaluate (D : LocalDevice) (x : Word) (w d : ℕ) : Bool × ℕ :=
  let start := Verification.loadPair D x (List.replicate w true)
  let (row,calls) := contract D.tick d (segment start (0-(d:ℤ)) (2*d+1))
  (D.read (row.head?.getD (D.load false .blank)),calls)

theorem one_trajectory (D : LocalDevice) [Preorder D.State] (inc : Increasing D) (e : D.State ≃ Fin k)
    (x : Word) (w d z : ℕ) (wide : d=x.length+w+z) :
    evaluate D x w d = (HistoryCNF.binarySATLanguage (HistoryWriter.Logical.file D e x w d z),d^2) := by
  rw [evaluate,contract_cone,top_file D inc e x w d z wide]; rfl

end PhysicalPnp.HistoryBoundaryMonotone
