import PhysicalPnp.PairHiddenQuantumSATBasis

/-! Each cycle stabilizer reads one encoded logical sign. Products of the
corresponding literal-failure projectors give the original clause penalties;
their commuting sum has exactly the classical violation counts as eigenvalues,
including on arbitrary complex superpositions. -/
namespace PhysicalPnp.PairHiddenQuantumSAT
open Std.Sat (CNF)
open CubicEncoding (sign)

theorem cycle_flip : ∀ (i : Fin 5) (x : PairHiddenQuantumBlock.Word),
    PairHiddenQuantumBlock.cycle (flipBit i x)=
      (PairHiddenQuantumBlock.cycle x ^^ x (i-1) ^^ x (i+1)) := by decide +kernel

theorem block_flip (i : Fin 5) (m x : PairHiddenQuantumBlock.Word) :
    PairHiddenQuantumBlock.amp m (flipBit i x)=
    sign (x (i-1))*sign (x (i+1))*sign (m i)*PairHiddenQuantumBlock.amp m x := by
  rw [PairHiddenQuantumBlock.amp,cycle_flip,PairHiddenQuantumBlock.amp]
  rw [flipBit,PairHiddenQuantumBlock.character_update]
  have toggle : (m i && (x i ^^ !(x i)))=m i := by cases m i <;> cases x i <;> rfl
  rw [toggle]
  simp only [CubicEncoding.sign_xor]
  ring

theorem amp_flip (p : Site b) (m x : Config b) : PairHiddenQuantumTensor.amp m (flip p x)=
    sign (value x (prev p))*sign (value x (next p))*sign (value m p)*PairHiddenQuantumTensor.amp m x := by
  let rest (y : Config b) := ∏s∈(Finset.univ.erase p.1),PairHiddenQuantumBlock.amp (m s) (y s)
  have split (y : Config b) : PairHiddenQuantumTensor.amp m y=PairHiddenQuantumBlock.amp (m p.1) (y p.1)*rest y :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ p.1)).symm
  have stable : rest (flip p x)=rest x :=
    Finset.prod_congr rfl (fun s hs=>by simp [flip,(Finset.mem_erase.mp hs).1])
  rw [split (flip p x),split x,stable,show flip p x p.1=flipBit p.2 (x p.1) by simp [flip],block_flip]
  change _=sign (x p.1 (p.2-1))*sign (x p.1 (p.2+1))*sign (m p.1 p.2)*_
  ring

theorem stabilizer_eigen (p : Site b) (m : Config b) :
    stabilizer p (graph m)=(sign (value m p) : ℂ) • graph m := by
  funext x
  rw [stabilizer_apply]
  simp only [graph,Pi.smul_apply,smul_eq_mul,amp_flip,Int.cast_mul]
  cases value x (prev p) <;> cases value x (next p) <;> simp [sign]

theorem stabilizers_commute (p q : Site b) : Commute (stabilizer p) (stabilizer q) :=
  diagonal_commute _ _ _ _ (stabilizer_eigen p) (stabilizer_eigen q)

theorem reject_eigen (p : Site b) (want : Bool) (m : Config b) :
    rejectBit p want (graph m)=(if value m p=want then (0:ℂ) else 1) • graph m := by
  funext x
  simp only [rejectBit,LinearMap.smul_apply,LinearMap.sub_apply,Module.End.one_apply,stabilizer_eigen,
    Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  cases value m p <;> cases want <;> norm_num [sign] <;> ring

theorem row_eigen (c : CNF.Clause (Site b)) (m : Config b) :
    row c (graph m)=(if c.eval (value m) then (0:ℂ) else 1) • graph m := by
  induction c with
  | nil => simp [row]
  | cons l c ih =>
    simp only [row,Module.End.mul_apply,ih,map_smul,reject_eigen,smul_smul,CNF.Clause.eval_cons]
    by_cases matchLit : value m l.1=l.2 <;> simp [matchLit]

theorem rows_commute (c d : CNF.Clause (Site b)) : Commute (row c) (row d) :=
  diagonal_commute _ _ _ _ (row_eigen c) (row_eigen d)

theorem row_idempotent (c : CNF.Clause (Site b)) : row c * row c=row c := by
  apply ext_graph
  intro m
  rw [Module.End.mul_apply,row_eigen,map_smul,row_eigen]
  cases c.eval (value m) <;> simp

theorem hamiltonian_eigen (F : CNF (Site b)) (m : Config b) :
    hamiltonian F (graph m)=(HotReadout.violations F (value m):ℂ) • graph m := by
  induction F with
  | nil => simp [hamiltonian,HotReadout.violations]
  | cons c F ih =>
    rw [hamiltonian,LinearMap.add_apply,row_eigen,ih,←add_smul]
    cases h : c.eval (value m) <;> simp [HotReadout.violations,h,add_comm]

/-- This criterion quantifies over every nonzero amplitude vector, including
superpositions of graph states with degenerate energies. -/
theorem eigenvalue_iff (F : CNF (Site b)) (z : ℂ) :
    (∃ψ : State b,ψ≠0 ∧ hamiltonian F ψ=z • ψ) ↔
      ∃m : Config b,(HotReadout.violations F (value m):ℂ)=z := by
  refine ⟨?_,?_⟩
  · rintro ⟨ψ,nz,eigen⟩
    obtain ⟨m,live⟩ := coefficient_ne_zero ψ nz
    have eq := coefficient_action _ _ (hamiltonian_eigen F) ψ m
    rw [eigen,map_smul,smul_eq_mul] at eq
    exact ⟨m,mul_right_cancel₀ live eq.symm⟩
  · rintro ⟨m,rfl⟩
    exact ⟨graph m,graph_ne_zero m,hamiltonian_eigen F m⟩

theorem zero_eigenvalue_iff (F : CNF (Site b)) :
    (∃ψ : State b,ψ≠0 ∧ hamiltonian F ψ=0) ↔ ∃x : Site b→Bool,F.eval x=true := by
  have spectrum := eigenvalue_iff F 0
  simp only [zero_smul,Nat.cast_eq_zero] at spectrum
  rw [spectrum]
  constructor
  · rintro ⟨m,h⟩
    exact ⟨value m,(HotReadout.violations_zero _ _).mp h⟩
  · rintro ⟨x,h⟩
    let m : Config b := fun i k=>x (i,k)
    have readout : value m=x := by funext ⟨i,k⟩; rfl
    exact ⟨m,(HotReadout.violations_zero _ _).mpr (readout ▸ h)⟩

end PhysicalPnp.PairHiddenQuantumSAT
