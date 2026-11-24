import PhysicalPnp.GroundReadoutBinarySolver

/-! The binary solver tries false when reconstructing each site. A coordinate
that can always be reset to false in a feasible assignment therefore receives
false in the returned vector, even after eliminating other sites. -/
namespace PhysicalPnp.GroundReadoutBinarySolver
open GroundReadoutBinary (Clause holds)

def FalseClosed (P : Spin n→Prop) (i : Fin n) := ∀x,P x → P (Function.update x i false)

private theorem reset_head (b : Bool) (x : Spin n) :
    Function.update (Fin.cons (α:=fun _ : Fin (n+1)=>Bool) b x) 0 false=Fin.cons (α:=fun _ : Fin (n+1)=>Bool) false x := by
  funext i
  cases i using Fin.cases <;> simp

private theorem reset_tail (b : Bool) (x : Spin n) (i : Fin n) :
    Function.update (Fin.cons (α:=fun _ : Fin (n+1)=>Bool) b x) i.succ false=Fin.cons (α:=fun _ : Fin (n+1)=>Bool) b (Function.update x i false) := by
  funext j
  cases j using Fin.cases with
  | zero => simp [Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i))]
  | succ j =>
    by_cases same : j=i
    · subst j; simp
    · simp [same,Function.update_of_ne]

theorem run_false_closed (n : ℕ) (T : Table n) (i : Fin n) (closed : FalseClosed (Allowed T) i)
    (v : Vector Bool n) (hit : run n T=some v) : read v i=false := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨y,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    rw [read_cons]
    cases i using Fin.cases with
    | zero =>
      obtain ⟨b,h⟩ := (forget_iff T _).mp (run_sound n (forget T) y found)
      have feasible := closed _ h
      rw [reset_head] at feasible
      obtain ⟨_,d,neighbors,_⟩ := (extend_iff ..).mp feasible
      simp [choose,(fits_iff T false y).mpr ⟨d,neighbors⟩]
    | succ i =>
      apply ih (forget T) i _ y found
      intro x h
      obtain ⟨b,ext⟩ := (forget_iff T x).mp h
      apply (forget_iff T _).mpr
      exact ⟨b,reset_tail b x i ▸ closed _ ext⟩

theorem solve_false_closed (cs : List (Clause n)) (i : Fin n) (closed : FalseClosed (holds cs) i)
    (v : Vector Bool n) (hit : solve cs=some v) : v.get i=false :=
  run_false_closed n (compile cs) i (fun x h=>(compile_iff ..).mpr (closed x ((compile_iff ..).mp h))) v hit

theorem unused (cs : List (Clause n)) (i : Fin n)
    (fresh : ∀c∈cs,c.1.1≠i ∧ c.2.1≠i) (v : Vector Bool n) (hit : solve cs=some v) : v.get i=false := by
  apply solve_false_closed cs i _ v hit
  intro x hx c hc
  obtain ⟨a,b⟩ := fresh c hc
  simpa only [GroundReadoutBinary.clause,Function.update_of_ne a,Function.update_of_ne b] using hx c hc

end PhysicalPnp.GroundReadoutBinarySolver
