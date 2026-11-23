import PhysicalPnp.ParityGuardProgram

/-! Two formulas give the same physically loaded program precisely when
they have the same pointwise violation counts on the declared variables. -/

namespace PhysicalPnp.ParityGuardProgram

open LocalReferenceSpin (Formula)
open ClauseWalshTemplate (coefficient records)
open ParityGuardBinaryFormula (program run)

theorem program_iff (F G : Formula n) (m : ℕ) (narrowF : ∀c∈F,c.length≤3)
    (narrowG : ∀c∈G,c.length≤3) (roomF : F.length≤m) (roomG : G.length≤m) :
    program F m=program G m ↔ ∀x,EqualityChainCut.violations F x=EqualityChainCut.violations G x := by
  constructor
  · intro same x
    have h := congrArg (fun bits=>run n m bits (Fin.cons true x)) same
    simp only [ParityGuardBinaryFormula.run_program,ParityGuardBinaryFormula.active F narrowF roomF,
      ParityGuardBinaryFormula.active G narrowG roomG] at h
    omega
  · intro energy
    have coefficients (s : Finset (Fin n)) : coefficient F s=coefficient G s := by
      have h := ClauseWalsh.coefficients_unique (records F) (records G)
        (fun x=>by rw [ClauseWalshTemplate.exact F narrowF,ClauseWalshTemplate.exact G narrowG,energy]) s
      simpa only [ClauseWalshTemplate.record_coeff F narrowF,ClauseWalshTemplate.record_coeff G narrowG] using h
    have rows : ParityGuardFormula.coefficients F=ParityGuardFormula.coefficients G :=
      funext fun i=>coefficients (ParityGuardFormula.key n i)
    funext s
    simp only [program,ParityGuardBinaryFormula.strength,coefficients ∅,rows]

theorem image_iff (F G : Formula n) (m : ℕ) (narrowF : ∀c∈F,c.length≤3)
    (narrowG : ∀c∈G,c.length≤3) (roomF : F.length≤m) (roomG : G.length≤m) :
    image F m=image G m ↔ ∀x,EqualityChainCut.violations F x=EqualityChainCut.violations G x := by
  rw [←program_iff F G m narrowF narrowG roomF roomG]
  constructor
  · intro same
    exact funext fun s=>by rw [←read_image F m,←read_image G m,same]
  · intro same
    apply Vector.ext
    intro i hi
    let j : Fin (length n m) := ⟨i,hi⟩
    let s := (address n m).symm j
    have a : address n m s=j := (address n m).apply_symm_apply j
    have h := (read_image F m s).trans ((congrFun same s).trans (read_image G m s).symm)
    simpa only [read,a] using h

end PhysicalPnp.ParityGuardProgram
