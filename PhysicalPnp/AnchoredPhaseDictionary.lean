import PhysicalPnp.AnchoredPhaseGridDegree
import PhysicalPnp.AnchoredWordGrid
import PhysicalPnp.AnchoredWordSection

/-! Fixing the common phase in a dictionary for the original verifier gives a
dictionary for the ordinary grid, in its induced order and with no extra rules.
Both the sparse pivot order and the bit order may depend on the input. -/
namespace PhysicalPnp.AnchoredPhaseGrid.Dictionary

open GridWitnessOrder (Site)

def mask (x : Var m → Bool) : Word :=
  VerifierMaskRigidity.fullMask (file m) (fun i => if h : i<m*m+1 then x ⟨i,h⟩ else false)

theorem accepts (x : Var m → Bool) :
    BinarySATVerifier.accepts (file m) (mask x)=true ↔ (formula m).eval x=true := by
  rw [mask,GridWitnessOrder.fullMask_iff (file m) _ (HistoryCNF.parse_serialize _) _,Std.Sat.CNF.eval_relabel]
  simp [Function.comp_def]

def Exact (o : Equiv.Perm (Var m)) (rules : List AnchoredWord.Ban) : Prop :=
  ∀ x : Var m → Bool, AnchoredWord.Valid rules (List.ofFn (x ∘ o)) ↔
    BinarySATVerifier.accepts (file m) (mask x)=true

def sites (m : ℕ) : {z : Var m // z≠phase m} ≃ Site m :=
  (finSuccAboveEquiv (phase m)).symm.trans (GridWitnessOrder.number m).symm

theorem site_remaining (z : {u : Var m // u≠phase m}) : site (sites m z)=z.val := by
  have same := congrArg Subtype.val ((finSuccAboveEquiv (phase m)).apply_symm_apply z)
  change ((finSuccAboveEquiv (phase m)).symm z).succ=z.val at same
  simpa only [site,sites,Equiv.trans_apply,Equiv.apply_symm_apply] using same

def gridOrder (o : Equiv.Perm (Var m)) : AnchoredGrid.Order m :=
  (AnchoredWord.Section.order o (phase m)).trans (sites m)

theorem sliced_exact (o : Equiv.Perm (Var m)) (rs : List AnchoredWord.Ban) (ok : Exact o rs) :
    AnchoredWord.Grid.Exact (gridOrder o) (AnchoredWord.Section.rules (o.symm (phase m)).val true rs) := by
  intro a
  have values (z : {u : Var m // u≠phase m}) : assignment true a z.val = a (sites m z) := by
    calc assignment true a z.val = assignment true a (site (sites m z)) := congrArg _ (site_remaining z).symm
         _ = _ := at_site ..
  have restricted := AnchoredWord.Section.ordered o (phase m) rs (assignment true a)
  simp only [at_phase,values] at restricted
  exact restricted.trans ((ok _).trans ((accepts _).trans ((section_true a).trans (GridWitnessOrder.native_iff a).symm)))

theorem every_order (m : ℕ) (hm : 2≤m) (o : Equiv.Perm (Var m)) (rs : List AnchoredWord.Ban)
    (ok : Exact o rs) : 2^((m-10)/4) ≤ rs.length :=
  (AnchoredWord.Grid.every_order m hm (gridOrder o) _ (sliced_exact o rs ok)).trans
    (AnchoredWord.Section.length_le ..)

private theorem file_cap (m : ℕ) : (file m).length ≤ 1+(2*(m*m+1)+3)*(16*m*m) := by
  apply (file_length m).trans
  have digits : (m*m+1).size ≤ m*m+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  gcongr
  omega

/-- One cofinal family simultaneously stalls every sparse sweep and exceeds
any proposed polynomial budget for an exact substring dictionary in any order. -/
theorem superpolynomial (p : Polynomial ℕ) (fromSize : ℕ) :
    ∃ m > fromSize, HistoryCNF.BinarySAT (file m) ∧
      (∀ pivots, ClauseSparseEliminate.sweep pivots (formula m) = ⟨formula m,[]⟩) ∧
      ∀ (o : Equiv.Perm (Var m)) (rs : List AnchoredWord.Ban), Exact o rs → p.eval (file m).length < rs.length := by
  let side : Polynomial ℕ := 4*Polynomial.X+10
  let cap : Polynomial ℕ := 1+(2*(side*side+1)+3)*(16*side*side)
  obtain ⟨d, _, scale⟩ := OraclePhysical.fresh_length (p.comp cap) fromSize
  let m := 4*d+10
  have size : p.eval (1+(2*(m*m+1)+3)*(16*m*m)) < 2^d := by
    simpa [cap,side,m,Polynomial.eval_comp] using scale
  have hm : 2≤m := by dsimp [m]; omega
  refine ⟨m,by dsimp [m]; omega,file_yes m,unchanged m hm,fun o rs ok => ?_⟩
  have lower := every_order m hm o rs ok
  rw [show (m-10)/4=d by dsimp [m]; omega] at lower
  exact ((MachineReduction.mono p (file_cap m)).trans_lt size).trans_le lower

end PhysicalPnp.AnchoredPhaseGrid.Dictionary
