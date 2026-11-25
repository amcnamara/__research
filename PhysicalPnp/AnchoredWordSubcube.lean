import PhysicalPnp.AnchoredWordSection

/-! Project an anchored dictionary onto any coordinate subcube. The original
order is arbitrary. A partial assignment, including one with scattered fixed
coordinates, never increases the number of forbidden substrings. -/
namespace PhysicalPnp.AnchoredWord.Subcube

private theorem onto {J : Type u} {V : Type v} (o : Fin n ≃ V) (e : J ↪ V)
    (full : Function.Surjective e) (x : (J → Bool) → V → Bool)
    (inside : ∀ a j, x a (e j)=a j) (rs : List Ban) :
    ∃ k, ∃ p : Fin k ≃ J, ∃ tt : List Ban, tt.length ≤ rs.length ∧
      ∀ a, Valid tt (List.ofFn (a ∘ p)) ↔ Valid rs (List.ofFn (x a ∘ o)) := by
  classical
  let f := Equiv.ofBijective e ⟨e.injective,full⟩
  refine ⟨n,o.trans f.symm,rs,le_rfl,fun a => ?_⟩
  have same : a ∘ (o.trans f.symm) = x a ∘ o := by
    funext i
    calc a (f.symm (o i)) = x a (e (f.symm (o i))) := (inside ..).symm
         _ = x a (o i) := congrArg (x a) (f.apply_symm_apply (o i))
  rw [same]

theorem restrict {J : Type u} (n : ℕ) {V : Type v} (o : Fin n ≃ V) (e : J ↪ V)
    (x : (J → Bool) → V → Bool) (inside : ∀ a j, x a (e j)=a j)
    (fixed : ∀ v, (∀ j, e j≠v) → ∀ a, x a v=x (fun _ => false) v) (rs : List Ban) :
    ∃ k, ∃ p : Fin k ≃ J, ∃ tt : List Ban, tt.length ≤ rs.length ∧
      ∀ a, Valid tt (List.ofFn (a ∘ p)) ↔ Valid rs (List.ofFn (x a ∘ o)) := by
  classical
  induction n generalizing V rs with
  | zero => exact onto o e (fun v => Fin.elim0 (o.symm v)) x inside rs
  | succ n ih =>
    by_cases full : Function.Surjective e
    · exact onto o e full x inside rs
    · obtain ⟨v,missing⟩ := Classical.not_forall.mp full
      have absent (j : J) : e j≠v := fun h => missing ⟨j,h⟩
      let small : J ↪ {z : V // z≠v} :=
        ⟨fun j => ⟨e j,absent j⟩, fun _ _ h => e.injective (congrArg Subtype.val h)⟩
      let values (a : J → Bool) (z : {z : V // z≠v}) := x a z.val
      have unchanged (z : {z : V // z≠v}) (h : ∀j, small j≠z) (a : J → Bool) :
          values a z = values (fun _ => false) z :=
        fixed z.val (fun j eq => h j (Subtype.ext eq)) a
      let bit := x (fun _ => false) v
      let cut := Section.rules (o.symm v).val bit rs
      obtain ⟨k,p,tt,sz,works⟩ := ih (Section.order o v) small values inside unchanged cut
      refine ⟨k,p,tt,sz.trans (Section.length_le ..),fun a => (works a).trans ?_⟩
      have h := Section.ordered o v rs (x a)
      rw [fixed v absent a] at h
      exact h

end PhysicalPnp.AnchoredWord.Subcube
