import PhysicalPnp.IncidenceBagColorMenuQuantum

/-! Orthogonal basis preparations attain the quantum dimension bound on the
same physical SAT files. Measuring the basis once realizes every classical
stored-record protocol as a special finite readout. -/
namespace PhysicalPnp.IncidenceBag.Color.SAT.Menu.Quantum

open Matrix
open scoped Matrix ComplexOrder
open QuantumSearchMixedAdvice (Density)
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]

def projector (j : J) : Positive J :=
  ⟨Matrix.diagonal (fun i=>if i=j then (1:ℂ) else 0),Matrix.posSemidef_diagonal_iff.mpr
    (fun i=>by split <;> simp)⟩

def label (j : J) : Density J where
  op:=(projector j).val
  positive:=(projector j).property
  trace_one:=by simp [projector,Matrix.trace_diagonal]

theorem observed (i j : J) : born (label i) (projector j)=if i=j then 1 else 0 := by
  simp [born,label,projector,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
  split <;> rename_i h
  · subst j; simp
  · simp [h,Ne.symm h]

private def ordering (J : Type*) [Fintype J] : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm

private theorem complete : (∑o,(projector (ordering J o)).val)=(identity J).val := by
  rw [(ordering J).sum_comp (fun j=>(projector j).val)]
  ext a b
  by_cases eq:a=b
  · subst b; simp [projector,identity,Matrix.sum_apply]
  · simp [projector,identity,Matrix.sum_apply,Matrix.diagonal_apply,Matrix.one_apply,eq]

def follow (E : Positive J) : Channel.Tree t q → Read J t q E
  | .done ps => .stop ps
  | .ask ask next => .reply ask (fun b=>follow E (next b))

omit [DecidableEq J] in
theorem follow_chance (E : Positive J) (T : Channel.Tree t q) (s : Bits k) (ρ : Density J) :
    chance (follow E T) s ρ=if wins (T.run (file s)) s then born ρ E else 0 := by
  induction T with
  | done ps => rfl
  | ask test next ih => exact ih _

def classicalRead (P : Channel.Protocol J q t) : Read J t q (identity J) :=
  .measure (fun i=>projector (ordering J i)) complete
    (fun i=>follow _ (P.reader (ordering J i)))

theorem exact_point (P : Channel.Protocol J q t) (s : Bits k) :
    chance (classicalRead P) s (label (P.prepare (file s)))=if Channel.succeeds P s then 1 else 0 := by
  let j:=P.prepare (file s)
  let pos:=(ordering J).symm j
  change (∑o,chance (follow (projector (ordering J o)) (P.reader (ordering J o))) s (label j))=_
  rw [Finset.sum_eq_single pos]
  · simp only [follow_chance,observed,pos,Equiv.apply_symm_apply,if_pos rfl]
    rfl
  · intro o _ distinct
    have ne : j≠ordering J o := fun eq=>distinct (by simp [pos,eq])
    simp [follow_chance,observed,ne]
  · simp

theorem exact_average (P : Channel.Protocol J q t) :
    average (classicalRead P) (fun s : Bits k=>label (P.prepare (file s)))=
      ((Channel.covered k P).card:ℝ)/2^k := by
  unfold average
  simp only [exact_point,Channel.covered,Finset.card_filter]
  push_cast
  apply congrArg (fun z : ℝ=>z/2^k)
  apply Finset.sum_congr rfl
  intro s _
  cases Channel.succeeds P s <;> rfl

theorem attained (b q h t : ℕ) :
    ∃ (r : Read (Bits b) t q (identity (Bits b))) (send : Bits (b+(q+h))→Density (Bits b)),
    average r send=((2^b*2^q*min t (2^h):ℕ):ℝ)/2^(b+(q+h)) := by
  let P:=Channel.prefixPlan b q h t
  exact ⟨classicalRead P,_,(exact_average P).trans (by rw [Channel.exact_prefix])⟩

end
end PhysicalPnp.IncidenceBag.Color.SAT.Menu.Quantum
