import PhysicalPnp.QuantumCausalPerturbation

/-! The ordinary one-site bit detector is a centered contraction. Its
normalized score is its Born probability on every state, including a
superposition after the perturbed circuit. The early-detection budget
therefore applies to this explicit instrument. -/
namespace PhysicalPnp.QuantumCausalPerturbation

open QuantumCausalCircuit
open QuantumCausalFiles (cells)
open QuantumSiteAlgebra (Op H projector file fileLength)
open QuantumSearchRegister (mode mode_norm)
open QuantumCoolingPinned (Bits)
open scoped InnerProductSpace
noncomputable section

def centered (i : Fin L) (q : Bool) : Op (Fin L) Bool := (2:ℂ) • projector i q - 1

theorem centered_apply (i : Fin L) (q : Bool) (v : Ket L) (x : Fin L→Bool) :
    centered i q v x=if x i=q then v x else -v x := by
  change (2:ℂ)*(projector i q v x)-v x=_
  rw [QuantumSiteAlgebra.projector_apply]
  split <;> ring

theorem centered_unit (i : Fin L) (q : Bool) (v : Ket L) : ‖centered i q v‖=‖v‖ := by
  have same : ‖centered i q v‖^2=‖v‖^2 := by
    simp only [PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro x _
    rw [centered_apply]
    split <;> simp
  nlinarith only [same,norm_nonneg (centered i q v),norm_nonneg v]

theorem centered_local (s : Finset (Fin L)) (i : Fin L) (hi : i∈s) (q : Bool) :
    centered i q∈(cells L Bool).algebra s :=
  ((cells L Bool).algebra s).sub_mem (((cells L Bool).algebra s).smul_mem
    (QuantumSiteAlgebra.projector_mem s hi q) (2:ℂ)) ((cells L Bool).algebra s).one_mem

theorem centered_score (i : Fin L) (q : Bool) (v : Ket L) (unit : ‖v‖=1) :
    score (centered i q) v=(expectation (projector i q) v).re := by
  change (1+(⟪v,(2:ℂ) • (projector i q v)-v⟫_ℂ).re)/2=(⟪v,projector i q v⟫_ℂ).re
  rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,unit]
  simp

theorem budget_per_layer (ss : List (Pulse L)) (ε : ℝ) (cap : ∀s∈ss,s.error≤ε) :
    budget ss ≤ ss.length*ε := by
  induction ss with
  | nil=>simp [budget]
  | cons s ss ih=>
    have one := cap s List.mem_cons_self
    have rest := ih (fun r hr=>cap r (List.mem_cons_of_mem _ hr))
    change s.error+budget ss≤(ss.length+1:ℕ)*ε
    push_cast
    linarith

def born (ss : List (Pulse L)) (i : Fin L) (q : Bool) (x : Fin L→Bool) :=
  (expectation (projector i q) (evolve ss (mode x))).re

theorem born_necessary (tail : Bits n) (a q : Bool) (ss : List (Pulse (fileLength tail)))
    (i : Fin (fileLength tail)) (atZero : i.val=0) (ε : ℝ) (cap : ∀s∈ss,s.error≤ε)
    (yes : 2/3≤born ss i q (file tail a a)) (no : born ss i q (file tail a (!a))≤1/3) :
    fileLength tail-4≤ss.length ∨ 1/6≤ss.length*ε := by
  have observation (x : Fin (fileLength tail)→Bool) : result ss (centered i q) x=born ss i q x :=
    centered_score i q _ ((evolves_unit ..).trans (mode_norm x))
  rw [←observation] at yes no
  have site : i∈initialRegion (fileLength tail) 0 := by simp [initialRegion,atZero]
  exact (necessary tail a ss (centered i q) (centered_local _ i site q)
    (fun v=>(centered_unit i q v).le) yes no).imp_right (fun bound=>bound.trans (budget_per_layer ss ε cap))

end
end PhysicalPnp.QuantumCausalPerturbation
