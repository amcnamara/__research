import PhysicalPnp.AnchoredPhaseGridInterior
import PhysicalPnp.AnchoredPhaseGridReadout
import PhysicalPnp.AnchoredWordSubcube
import PhysicalPnp.AnchoredWordGrid

/-! One file of each pair has a full grid of free sites after the four
boundary pins are satisfied. Every dictionary for its verifier restricts
to a dictionary for that interior grid, whatever its original bit order. -/
namespace PhysicalPnp.AnchoredPhaseGrid.PairBound

open GridWitnessOrder (Site)

def Exact (m : ℕ) (b : Bool) (o : Equiv.Perm (Var (m+3))) (rs : List AnchoredWord.Ban) : Prop :=
  ∀ x : Var (m+3) → Bool, AnchoredWord.Valid rs (List.ofFn (x ∘ o)) ↔
    BinarySATVerifier.accepts (Pins.matched m b)
      (VerifierMaskRigidity.fullMask (Pins.matched m b) (Interior.numeric x))=true

theorem positive (m : ℕ) (hm : 2≤m) (o : Equiv.Perm (Var (m+3))) (rs : List AnchoredWord.Ban)
    (ok : Exact m true o rs) : 2^((m-10)/4) ≤ rs.length := by
  have fixed (v : Var (m+3)) (out : ∀j : Site m, Interior.address j≠v) (a : Site m → Bool) :
      Interior.install a v=Interior.install (fun _ : Site m => false) v :=
    (Interior.install_outside a v out).trans (Interior.install_outside _ v out).symm
  obtain ⟨k,p,tt,sz,h⟩ := AnchoredWord.Subcube.restrict _ o Interior.address Interior.install
    Interior.install_inside fixed rs
  have nk : k=m*m := by simpa using Fintype.card_congr (p.trans (GridWitnessOrder.number m))
  subst k
  apply (AnchoredWord.Grid.every_order m hm p tt ?_).trans sz
  intro a
  exact (h a).trans ((ok _).trans ((Interior.installed_mask m a).trans (GridWitnessOrder.native_iff a).symm))

/-- A vacuous forbidden pattern rejects all assignments on the negative
file. The differing bit is a real change in the accepted witness language. -/
theorem negative (m : ℕ) (o : Equiv.Perm (Var (m+3))) :
    Exact m false o [⟨0,[]⟩] := by
  intro x
  have no : ¬HistoryCNF.BinarySAT (Pins.matched m false) := by simp [Pins.matched_sat]
  constructor
  · intro accepted
    exact False.elim (accepted ⟨0,[]⟩ (by simp) (by simp [AnchoredWord.Fits]))
  · intro win
    apply False.elim
    apply no
    exact (HistoryCNF.binarySATLanguage_correct _).mp
      ((BinarySATGrammar.sat_iff _).mpr ⟨_,(BinarySATMembership.accepts_iff _ _).mp win⟩)

private theorem cap (m : ℕ) : (Pins.matched m true).length ≤
    1+(2*((m+3)*(m+3)+1)+3)*(16*(m+3)*(m+3)+8) := by
  unfold Pins.matched
  apply (Pins.length_bound ..).trans
  have digits : ((m+3)*(m+3)+1).size ≤ (m+3)*(m+3)+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  gcongr
  omega

/-- The same size-matched pair has computable positive and negative
certificates, a single-bit input edit, and no polynomial exact dictionary
for the positive file, even with input-specific variable order. -/
theorem superpolynomial (p : Polynomial ℕ) (fromSize : ℕ) :
    ∃ m>fromSize, (∃ front back : Word, Pins.matched m true=front++[true]++back ∧
        Pins.matched m false=front++[false]++back) ∧
      (∀ b, Readout.Certified (Pins.matched m b) b) ∧
      ∀ (o : Equiv.Perm (Var (m+3))) (rs : List AnchoredWord.Ban),
        Exact m true o rs → p.eval (Pins.matched m true).length < rs.length := by
  let big : Polynomial ℕ := (4*Polynomial.X+10)+3
  let bound : Polynomial ℕ := 1+(2*(big*big+1)+3)*(16*big*big+8)
  obtain ⟨d,_,scale⟩ := OraclePhysical.fresh_length (p.comp bound) fromSize
  let m := 4*d+10
  have size : p.eval (1+(2*((m+3)*(m+3)+1)+3)*(16*(m+3)*(m+3)+8)) < 2^d := by
    simpa [bound,big,m,Polynomial.eval_comp] using scale
  refine ⟨m,by dsimp [m]; omega,Pins.one_bit m,Readout.matched_certified m,fun o rs ok => ?_⟩
  have lower := positive m (by dsimp [m]; omega) o rs ok
  rw [show (m-10)/4=d by dsimp [m]; omega] at lower
  exact ((MachineReduction.mono p (cap m)).trans_lt size).trans_le lower

end PhysicalPnp.AnchoredPhaseGrid.PairBound
