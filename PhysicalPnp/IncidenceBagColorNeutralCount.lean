import PhysicalPnp.IncidenceBagColorNeutral

/-! Count distinct choices of the neutral helper with fixed source truth
values. Earlier choices become immaterial after a later literal is selected.
Literal order can therefore change the number of valid physical layouts
at a single clause exponentially while preserving all satisfying assignments. -/
namespace PhysicalPnp.IncidenceBag.Color.SAT.Neutral

open Std.Sat

private def carryAt (v t : Bits n) : Fin (n+1) → Bool :=
  Fin.induction false (fun j prev => route (t j) prev (v j))

def output (v t : Bits n) := carryAt v t (Fin.last n)

private theorem restrict_prefix (v t : Bits (n+1)) (i : Fin (n+1)) :
    carryAt v t i.castSucc = carryAt (v ∘ Fin.castSucc) (t ∘ Fin.castSucc) i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    change route (t j.castSucc) (carryAt v t j.castSucc.castSucc) (v j.castSucc) =
      route (t j.castSucc) (carryAt (v ∘ Fin.castSucc) (t ∘ Fin.castSucc) j.castSucc) (v j.castSucc)
    rw [ih]

private theorem output_snoc (v : Bits (n+1)) (t : Bits n) (b : Bool) :
    output v (Fin.snoc t b) = route b (output (v ∘ Fin.castSucc) t) (v (Fin.last n)) := by
  change route ((Fin.snoc (α:=fun _ : Fin (n+1) => Bool) t b) (Fin.last n)) (carryAt v (Fin.snoc t b) (Fin.last n).castSucc) _ = _
  rw [Fin.snoc_last,restrict_prefix]
  have init : (Fin.snoc t b : Bits (n+1)) ∘ Fin.castSucc=t := by funext i; simp
  rw [init]
  rfl

def count (v : Bits n) := ∑ t : Bits n,(output v t).toNat

def weight (v : Bits n) := ∑ j : Fin n,if v j then 2^j.val else 0

theorem count_eq (v : Bits n) : count v=weight v := by
  induction n with
  | zero =>
    have empty (t : Bits 0) : output v t=false := rfl
    simp [count,weight,empty]
  | succ n ih =>
    have combined : count v =
        count (v ∘ Fin.castSucc) + ∑ _t : Bits n,(v (Fin.last n)).toNat := by
      calc
        count v = ∑ p : Bool × Bits n,(output v (Fin.snoc p.2 p.1)).toNat := by
          exact ((Fin.snocEquiv (fun _ : Fin (n+1) => Bool)).sum_comp
            (fun t => (output v t).toNat)).symm
        _ = _ := by
          rw [Fintype.sum_prod_type,Fintype.sum_bool]
          simp [output_snoc,route,count]; omega
    rw [combined,ih]
    unfold weight
    rw [Fin.sum_univ_castSucc (fun j : Fin (n+1) => if v j then 2^j.val else 0)]
    simp only [weight,Function.comp_apply,Fin.coe_castSucc,Fin.val_last,Finset.sum_const,
      Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
    cases v (Fin.last n) <;> simp

def truthRow (c : CNF.Clause (Fin n)) (a : Bits n) : Bits c.length :=
  fun i => a (c.get i).1 == (c.get i).2

theorem layout_iff (c : CNF.Clause (Fin n)) (a : Bits n) (t : Bits c.length) :
    Admits c a t ↔ output (truthRow c a) t=true := row_exact c a t

/-- Cardinality counts distinguishable helper-position masks. It collapses
all colorings that realize the same mask. -/
theorem layout_count (c : CNF.Clause (Fin n)) (a : Bits n) :
    (Finset.univ.filter (fun t : Bits c.length => output (truthRow c a) t=true)).card =
      ∑ j : Fin c.length,if a (c.get j).1 == (c.get j).2 then 2^j.val else 0 := by
  change _ = weight (truthRow c a)
  rw [←count_eq,count]
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases output (truthRow c a) i <;> rfl

theorem single_count (j : Fin n) : count (fun i => i==j)=2^j.val := by
  rw [count_eq,weight]
  simp

end PhysicalPnp.IncidenceBag.Color.SAT.Neutral
