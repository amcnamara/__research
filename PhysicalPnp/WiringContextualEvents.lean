import PhysicalPnp.WiringContextual

/-! A projective measurement with three classical outcomes can realize an
arbitrary Boolean function of that measurement by summing its outcome
projectors. All measurements here act on the same four rational coordinates. -/
namespace PhysicalPnp.WiringContextual

structure Context where
  outcome : Fin 3 → Mat
  herm : ∀ i, (outcome i).IsHermitian
  mul : ∀ i j, outcome i*outcome j=if i=j then outcome i else 0
  total : ∑ i,outcome i=1

namespace Context

def event (C : Context) (a : Fin 3 → Bool) : Mat := ∑ i, if a i then C.outcome i else 0

theorem event_false (C : Context) : C.event (fun _ => false)=0 := by simp [event]
theorem event_true (C : Context) : C.event (fun _ => true)=1 := by simp [event,C.total]
theorem event_single (C : Context) (j : Fin 3) : C.event (fun i => decide (i=j))=C.outcome j := by
  simp [event]

theorem event_not (C : Context) (a : Fin 3 → Bool) : C.event (fun i => !(a i))=1-C.event a := by
  apply eq_sub_of_add_eq
  rw [←C.total,event,event,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases a i <;> simp

theorem event_hermitian (C : Context) (a : Fin 3 → Bool) : (C.event a).IsHermitian := by
  rw [event,Fin.sum_univ_three]
  have h (i : Fin 3) : (if a i then C.outcome i else 0).IsHermitian := by
    cases a i <;> simp [C.herm,Matrix.isHermitian_zero]
  exact ((h 0).add (h 1)).add (h 2)

theorem outcome_event (C : Context) (i : Fin 3) (b : Fin 3 → Bool) :
    C.outcome i*C.event b=if b i then C.outcome i else 0 := by
  rw [event,Finset.mul_sum,Finset.sum_eq_single i]
  · cases b i <;> simp [C.mul]
  · intro j _ hj
    cases b j <;> simp [C.mul,hj.symm]
  · simp

theorem event_mul (C : Context) (a b : Fin 3 → Bool) :
    C.event a*C.event b=C.event (fun i => a i && b i) := by
  rw [event,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  cases ha : a i <;> simp [outcome_event,ha]

theorem event_idempotent (C : Context) (a : Fin 3 → Bool) : C.event a*C.event a=C.event a := by
  simp [event_mul]

theorem exact_one (C : Context) (a b c : Fin 3 → Bool)
    (one : ∀ i,(a i).toNat+(b i).toNat+(c i).toNat=1) :
    C.event a+C.event b+C.event c=1 := by
  rw [←C.total,event,event,event,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := one i
  cases ha:a i <;> cases hb:b i <;> cases hc:c i <;> simp_all

end Context

private theorem reverse_zero {A B : Mat} (ha : A.IsHermitian) (hb : B.IsHermitian) (h : A*B=0) :
    B*A=0 := by
  simpa only [Matrix.conjTranspose_mul,ha.eq,hb.eq,Matrix.conjTranspose_zero] using
    congrArg Matrix.conjTranspose h

/-- One joint measurement for the three names of a particular board row. -/
def rowContext (t : SharingCircle.Triple Site) (mem : t∈board) : Context where
  outcome := ![projector t.a,projector t.b,projector t.c]
  herm i := by fin_cases i <;> exact hermitian _
  mul i j := by
    obtain ⟨ab,ac,bc⟩ := orthogonal t mem
    have ba := reverse_zero (hermitian _) (hermitian _) ab
    have ca := reverse_zero (hermitian _) (hermitian _) ac
    have cb := reverse_zero (hermitian _) (hermitian _) bc
    fin_cases i <;> fin_cases j <;> simp [idempotent,ab,ac,bc,ba,ca,cb]
  total := by rw [Fin.sum_univ_three]; exact partition t mem

end PhysicalPnp.WiringContextual
