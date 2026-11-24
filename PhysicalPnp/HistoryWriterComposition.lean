import PhysicalPnp.MachineReduction

/-! Composition of native single-tape word writers, preserving the displayed
output of the second stage. A stage can reuse the preceding decoded tape
without copying it, including cells the second stage never visits. -/

namespace PhysicalPnp.HistoryWriter

open MachineReduction ConeLoader
open private first_halt front_run front firstCode Linked Linked.mk Linked.control Linked.position Linked.tape linked_run secondCode fromD Code Cell
  from PhysicalPnp.MachineReduction
open private readSymbol from PhysicalPnp.ConeLoaderTable

/-- The two finite output decodings compose cell by cell. -/
noncomputable def composedDisplay (E D : Machine) (a : Symbol E.workSymbols → Mark)
    (b : Symbol D.workSymbols → Mark) : Symbol (compose E D a).workSymbols → Mark :=
  b ∘ fromD (E := E) (D := D) a ∘ readSymbol (table E D a) (Fintype.equivFin _)

theorem comp_run (E D : Machine) (a : Symbol E.workSymbols → Mark) (b : Symbol D.workSymbols → Mark)
    (x y z : Word) (u v : ℕ) (i j : Bool)
    (h₁ : (E.run (E.initial x []) u).control = .halt i)
    (out₁ : Fresh E a y (E.run (E.initial x []) u))
    (h₂ : (D.run (D.initial y []) v).control = .halt j)
    (out₂ : Fresh D b z (D.run (D.initial y []) v)) :
    ∃ t ≤ u + v, let c := (compose E D a).run ((compose E D a).initial x []) t
                 c.control = .halt j ∧ Fresh _ (composedDisplay E D a b) z c := by
  obtain ⟨k,hk,e,live⟩ := first_halt E (E.initial x []) u h₁
  have h := front_run E D a x k live
  rw [e] at h
  have initial : Linked (E := E) (D := D) a (front (E.run (E.initial x []) u)) (D.initial y []) := by
    refine Linked.mk out₁.1 ?_ (congrArg (fun t : ℤ → Mark => Sum.inl ∘ t) out₁.2)
    change firstCode (D := D) ((E.run (E.initial x []) u).control) = Sum.inl (Sum.inr 0)
    rw [h₁]; rfl
  have end_ := linked_run E D a initial v
  rw [← h, ← Table.run_add] at end_
  let P := table E D a
  let states := Fintype.equivFin (Code E D)
  let alphabet := Fintype.equivFin (Cell E D)
  have view := P.view_run states alphabet ((P.machine states alphabet).initial x []) (k+v)
  rw [P.view_initial] at view
  refine ⟨k+v, Nat.add_le_add_right hk _, P.machine_halts states alphabet x _ _ ?_,
    (P.machine_pos states alphabet x _).trans ((Linked.position end_).trans out₂.1), ?_⟩
  · exact (Linked.control end_).trans (congrArg secondCode h₂)
  · funext s
    exact (congrArg (fun c => b (fromD a (Frame.tape c s))) view).trans
      ((congrArg b (congrFun (Linked.tape end_) s)).trans (congrFun out₂.2 s))

/-- The two machine clocks compose as p(n)+q(n+p(n)). -/
theorem writes_comp {f g : Word → Word} (first : Writes f) (second : Writes g) : Writes (g ∘ f) := by
  obtain ⟨E,a,p,blank₁,run₁⟩ := first
  obtain ⟨D,b,q,blank₂,run₂⟩ := second
  refine ⟨compose E D a, composedDisplay E D a b, p+q.comp (Polynomial.X+p), ?_, ?_⟩
  · change b (.inl (a (.inl .blank))) = _
    rw [blank₁,blank₂]
  · intro x
    obtain ⟨u,hu,i,halt₁,out₁⟩ := run₁ x
    obtain ⟨v,hv,j,halt₂,out₂⟩ := run₂ (f x)
    obtain ⟨t,time,done⟩ := comp_run E D a b x (f x) (g (f x)) u v i j halt₁ out₁ halt₂ out₂
    refine ⟨t,?_,j,done⟩
    rw [Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X]
    apply time.trans (Nat.add_le_add hu (hv.trans ?_))
    apply mono q
    have h := output_length E a blank₁ x (f x) u out₁
    omega

end PhysicalPnp.HistoryWriter
