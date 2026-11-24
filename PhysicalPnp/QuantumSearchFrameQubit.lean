import PhysicalPnp.QuantumSearchFrame

/-! Eight distinct advice rays of one qubit attain exact one-query
recovery on eight target addresses. The four bases use rational
rotations so every overlap can be checked in exact arithmetic. -/

namespace PhysicalPnp.QuantumSearchFrame

open QuantumSearchHybrid (pack)
open QuantumSearchRegister (Memory)
open scoped InnerProductSpace

noncomputable section

abbrev Address := Fin 4 × Bool

private def cosine : Fin 4→ℚ := ![1,3/5,5/13,8/17]
private def sine : Fin 4→ℚ := ![0,4/5,12/13,15/17]
private def entry (i : Fin 4) (a b : Bool) : ℚ :=
  match a,b with
  | false,false | true,true=>cosine i
  | false,true=>sine i
  | true,false=> -sine i

def qubit (p : Address) : Memory Bool := pack (fun b=>(entry p.1 p.2 b:ℂ))

private def dot (p q : Address) : ℚ :=
  entry p.1 p.2 false*entry q.1 q.2 false+entry p.1 p.2 true*entry q.1 q.2 true

private theorem gram (p q : Address) : ⟪qubit p,qubit q⟫_ℂ=(dot p q:ℂ) := by
  rw [PiLp.inner_apply,Fintype.sum_bool]
  simp [qubit,pack,RCLike.inner_apply,dot,mul_comm,add_comm]

private theorem within : ∀(i : Fin 4) (a b : Bool),dot (i,a) (i,b)=if a=b then 1 else 0 := by
  intro i a b
  fin_cases i <;> cases a <;> cases b <;> norm_num [dot,entry,cosine,sine]

private theorem rotated (i : Fin 4) : Orthonormal ℂ (fun a=>qubit (i,a)) := by
  rw [orthonormal_iff_ite]
  intro a b
  rw [gram,within]
  split <;> norm_num

private def orientations (i : Fin 4) : OrthonormalBasis Bool ℂ (Memory Bool) :=
  OrthonormalBasis.mk (rotated i) ((rotated i).linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge

def eight := fourBases orientations

theorem prepared (p : Address) : eight.ket p=qubit p := by
  change orientations p.1 p.2=_
  simp [orientations]

set_option maxHeartbeats 1200000 in
/-- Cross-basis addresses have neither equal rays nor orthogonal rays.
Their squared overlap lies strictly between zero and one. -/
theorem overlap (p q : Address) (different : p.1≠q.1) :
    0<‖⟪eight.ket p,eight.ket q⟫_ℂ‖^2 ∧ ‖⟪eight.ket p,eight.ket q⟫_ℂ‖^2<1 := by
  have check : ∀p q : Address,p.1≠q.1 → 0<(dot p q)^2 ∧ (dot p q)^2<1 := by
    rintro ⟨i,a⟩ ⟨j,b⟩
    fin_cases i <;> fin_cases j <;> cases a <;> cases b <;> norm_num [dot,entry,cosine,sine]
  have ok := check p q different
  rw [prepared,prepared,gram]
  have cast : ((dot p q:ℚ):ℂ)=((dot p q:ℝ):ℂ) := by norm_cast
  rw [cast,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact_mod_cast ok

theorem eight_exact (p : Address) :
    QuantumSearchRegister.finalState (device eight) 1 p (qubit p)=QuantumSearchRegister.mode p := by
  rw [←prepared]
  exact final_ket eight p

end
end PhysicalPnp.QuantumSearchFrame
