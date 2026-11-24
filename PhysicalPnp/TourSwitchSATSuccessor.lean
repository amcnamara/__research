import PhysicalPnp.TourSwitchSAT

/-! Convert a successor permutation with one orbit into a cyclic order by
following its arrows, and convert the order back by conjugating rotation.
The inverse lookup in the order scans a public bounded list. -/
namespace PhysicalPnp.TourSwitchSAT

open Equiv Equiv.Perm

def follow (p : Perm (Fin n)) (root : Fin n) : ℕ → Fin n
  | 0 => root
  | k+1 => p (follow p root k)

theorem follow_pow (p : Perm (Fin n)) (root : Fin n) (k : ℕ) : follow p root k=(p^k) root := by
  induction k with
  | zero => rfl
  | succ k ih => rw [follow,ih,pow_succ',mul_apply]

private theorem onto (p : Perm (Fin n)) (root : Fin n) (tour : p.IsCycleOn Set.univ) :
    Function.Surjective (fun t : Fin n => follow p root t.val) := by
  have h : p.IsCycleOn (Finset.univ : Finset (Fin n)) := by simpa using tour
  intro j
  obtain ⟨k,lt,eq⟩ := h.exists_pow_eq (Finset.mem_univ root) (Finset.mem_univ j)
  exact ⟨⟨k,by simpa using lt⟩,(follow_pow ..).trans eq⟩

private def index (p : Perm (Fin n)) (root v : Fin n) : Fin n :=
  ((List.finRange n).find? (fun i => follow p root i.val == v)).getD root

private theorem index_spec (p : Perm (Fin n)) (root v : Fin n) (tour : p.IsCycleOn Set.univ) :
    follow p root (index p root v).val=v := by
  unfold index
  cases found : (List.finRange n).find? (fun i => follow p root i.val == v) with
  | some i =>
    have hit := List.find?_some (p:=fun j : Fin n => follow p root j.val == v) found
    exact beq_iff_eq.mp hit
  | none =>
    obtain ⟨i,hit⟩ := onto p root tour v
    have no := List.find?_eq_none.mp found i (List.mem_finRange i)
    simp [hit] at no

def order (p : Perm (Fin n)) (root : Fin n) (tour : p.IsCycleOn Set.univ) : Perm (Fin n) where
  toFun t := follow p root t.val
  invFun := index p root
  left_inv _ := (Finite.injective_iff_surjective.mpr (onto p root tour)) (index_spec p root _ tour)
  right_inv v := index_spec p root v tour

theorem order_edge (p : Perm (Fin n)) (root : Fin n) (tour : p.IsCycleOn Set.univ) (t : Fin n) :
    order p root tour (finRotate n t)=p (order p root tour t) := by
  cases n with
  | zero => exact Fin.elim0 root
  | succ n =>
    change follow p root (finRotate _ t).val=p (follow p root t.val)
    by_cases last : t=Fin.last n
    · subst t
      have h : p.IsCycleOn (Finset.univ : Finset (Fin (n+1))) := by simpa using tour
      have home : (p^(n+1)) root=root := by simpa using h.pow_card_apply (Finset.mem_univ root)
      rw [finRotate_last,Fin.val_zero,follow,Fin.val_last,←follow,follow_pow,home]
    · rw [coe_finRotate_of_ne_last last,follow]

def successor (o : Perm (Fin n)) : Perm (Fin n) := o * finRotate n * o⁻¹

theorem rotation_cycle (n : ℕ) : (finRotate n).IsCycleOn Set.univ := by
  match n with
  | 0 => exact isCycleOn_of_subsingleton _ _
  | 1 => exact isCycleOn_of_subsingleton _ _
  | k+2 =>
    have support : {x : Fin (k+2) | finRotate (k+2) x ≠ x} = Set.univ := by
      ext x
      simp
    rw [←support]
    exact isCycle_finRotate.isCycleOn

theorem successor_cycle (o : Perm (Fin n)) : (successor o).IsCycleOn Set.univ := by
  simpa [successor,o.surjective.range_eq] using (rotation_cycle n).conj (g:=o)

theorem successor_edge (A : Board n) (o : Perm (Fin n)) (h : Follows A o) (v : Fin n) :
    A v (successor o v)=true := by
  simpa [successor,mul_apply] using h (o.symm v)

theorem follows_order (A : Board n) (p : Perm (Fin n)) (root : Fin n) (tour : p.IsCycleOn Set.univ)
    (valid : ∀i,A i (p i)=true) : Follows A (order p root tour) := by
  intro t
  rw [order_edge]
  exact valid _

theorem successor_iff (A : Board n) (root : Fin n) :
    HistoryCNF.BinarySAT (file A) ↔ ∃p : Perm (Fin n),(∀i,A i (p i)=true) ∧ p.IsCycleOn Set.univ := by
  rw [satisfiable_iff]
  exact ⟨fun ⟨o,h⟩ => ⟨successor o,successor_edge A o h,successor_cycle o⟩,
    fun ⟨p,valid,tour⟩ => ⟨order p root tour,follows_order A p root tour valid⟩⟩

theorem successor_mask (A : Board n) (p : Perm (Fin n)) (root : Fin n) (tour : p.IsCycleOn Set.univ)
    (valid : ∀i,A i (p i)=true) :
    BinarySATVerifier.accepts (file A) (mask A (order p root tour))=true :=
  mask_accepts _ _ (follows_order A p root tour valid)

end PhysicalPnp.TourSwitchSAT
